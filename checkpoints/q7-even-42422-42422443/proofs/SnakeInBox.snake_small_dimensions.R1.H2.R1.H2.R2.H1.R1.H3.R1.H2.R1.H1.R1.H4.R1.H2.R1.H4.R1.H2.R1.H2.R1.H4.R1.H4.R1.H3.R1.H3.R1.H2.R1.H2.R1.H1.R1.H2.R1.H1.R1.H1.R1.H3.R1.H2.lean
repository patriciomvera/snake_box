import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s37068 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 792721502327144480) (lf 90117)) (node (lf 87421577519247) (lf 1144016570537721914) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926090784102505085681668) (lf 9371972910223507357750) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859755) (lf 124807187578918) (lf 1859755) (lf 1859755))) (node (node (lf 1646725) (lf 126454441230341) (lf 140750106181670) (lf 1646725)) (node (lf 3825541159) (lf 1008908577555300396) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301387) (lf 126450682986574) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389566565) (lf 124809335308356) (lf 8389566565) (lf 8389566565))) (node (node (lf 14026940557) (lf 1144014369970962486) (lf 7969930293024530235454) (lf 14026940557)) (node (lf 6863008549520194945170) (lf 1008908577555300398) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118761685926086) (lf 9298194964217533874272) (lf 118761685926086) (lf 118761685926086)) (node (lf 3187075) (lf 1153040261258608652) (lf 3187075) (lf 3187075))) (node (node (lf 12416393367) (lf 1035953267547095140) (lf 12416393367) (lf 12416393367)) (node (lf 11585104751532957843482) (lf 1135006070466002996) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 141302345441441) (lf 1022408384944848918) (lf 141302345441441) (lf 141302345441441)) (node (lf 3457325) (lf 7969822183543728963604) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597573) (lf 3260777) (lf 990896382364074016) (lf 1597573)) (node (lf 15100813471) (lf 117658348077140) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768226848774) (lf 1144016568389845050) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676941) (lf 1022425978875985968) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476770955) (lf 126450682658821) (lf 990896383437815856) (lf 11476770955)) (node (lf 3154485291) (lf 139646433083436) (lf 3154485291) (lf 3154485291)) (node (lf 7449747535) (lf 1135030259721961550) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 140752723771472) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 1144026464464650316) (lf 1153035867104346182) (lf 12013723795)) (node (lf 134702591025317) (lf 125351037091886) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384921) (lf 1022407284762116108) (lf 14564384921) (lf 14564384921)) (node (lf 3195149) (lf 1153012773601722382) (lf 3195149) (lf 3195149))) (node (node (lf 10671579283) (lf 98966650126380) (lf 10671579283) (lf 10671579283)) (node (lf 139100906021045) (lf 8412724202890844700724) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 103364428587034) (lf 1876069) (lf 1876069)) (node (lf 3178809) (lf 7010456384819777716246) (lf 3178809) (lf 3178809)))) (node (node (node (lf 565253) (lf 3449251) (lf 846773497975144484) (lf 565253)) (node (lf 1351717) (lf 1144034162723766362) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 9371972912422530613306) (lf 7047028805) (lf 7047028805)) (node (lf 17248919729) (lf 124809335210040) (lf 17248919729) (lf 17248919729))) (node (node (lf 13758505101) (lf 117656670355502) (lf 140750106329144) (lf 13758505101)) (node (lf 34637904994343) (lf 1144034160575987756) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728595) (lf 1144034160575987796) (lf 1728595) (lf 1728595)) (node (lf 2089211) (lf 5903624713299868942348) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 117656804573268) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 1026940568519524398) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305051) (lf 1130491476929937422) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 1153035863346249742) (lf 3162391) (lf 3162391))) (node (node (lf 10805797013) (lf 10603888686) (lf 10805797013) (lf 10805797013)) (node (lf 140200551866551) (lf 7896125297933001785398) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563297027211302) (lf 103364831240224) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178821) (lf 990910675344359446) (lf 3178821) (lf 3178821)))) (node (node (node (lf 204805) (lf 8926167047) (lf 1153029267752779812) (lf 204805)) (node (lf 30239724216359) (lf 125351036829740) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107521035) (lf 8265105227498765598796) (lf 6107521035) (lf 6107521035)) (node (lf 811091) (lf 14765490275) (lf 811091) (lf 811091))) (node (node (lf 1140973581) (lf 1026919680147488820) (lf 140750643232836) (lf 1140973581)) (node (lf 1466419) (lf 1135006070465789998) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 8486529212276024311894) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2089087) (lf 7674584201973245181964) (lf 2089087) (lf 2089087))) (node (node (lf 7896026202252887867526) (lf 1144031962022789206) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813353) (lf 8486322028001467220020) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523538511) (lf 1022408384810631188) (lf 8523538511) (lf 8523538511)) (node (lf 3359011) (lf 846764700808249364) (lf 3359011) (lf 3359011))) (node (node (lf 12684796045) (lf 837769596852715574) (lf 12684796045) (lf 12684796045)) (node (lf 1597507) (lf 1135007169977679926) (lf 1597507) (lf 1597507)) (node (lf 892971) (lf 140754333990944) (lf 892971) (lf 892971)) (node (lf 3244369) (lf 7305766421785276301338) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286727) (lf 3490145) (lf 990893083829141536) (lf 286727)) (node (lf 7010483411371519295630) (lf 981896879556739148) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 125907840311491) (lf 918836584202731578) (lf 125907840311491) (lf 125907840311491)) (node (lf 9224444023323630321834) (lf 1022431475763118118) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1384601) (lf 139648581034110) (lf 140752253665318) (lf 1384601)) (node (lf 7046766629) (lf 112155823800364) (lf 7046766629) (lf 7046766629)) (node (lf 114912724033677) (lf 1008923970718318670) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852564533) (lf 1130517868967493702) (lf 7852564533) (lf 7852564533))) (node (node (lf 7674638256168252850316) (lf 981886982408585274) (lf 140752253861950) (lf 7674638256168252850316)) (node (lf 11363716797751741530148) (lf 1144016568389681198) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 118211594469526) (lf 9372081021903331885156) (lf 118211594469526) (lf 118211594469526)) (node (lf 3326211) (lf 1153002877996924942) (lf 3326211) (lf 3326211))) (node (node (lf 14563877013) (lf 1144039658134208519) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559979) (lf 1008905279020630068) (lf 105016045559979) (lf 105016045559979)) (node (lf 1153045214430625952) (lf 124807187447830) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3440943) (lf 972880883537870868) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597575) (lf 3391851) (lf 990906277968871456) (lf 1597575)) (node (lf 1335331) (lf 138549069316180) (lf 1335331) (lf 1335331)) (node (lf 963880284776317062) (lf 1035930175722389562) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927759) (lf 124806381764656) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624270987) (lf 139646903238700) (lf 1153029268558086192) (lf 13624270987)) (node (lf 3959775267) (lf 125351037141036) (lf 3959775267) (lf 3959775267)) (node (lf 1712209) (lf 1144039658134208590) (lf 1712209) (lf 1712209)) (node (lf 16443449529) (lf 124809066119256) (lf 16443449529) (lf 16443449529))) (node (node (lf 7748434236364146507923) (lf 117656670355534) (lf 990910679236673616) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 117653516222510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794139) (lf 103363489062924) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 855787292823371790) (lf 3162383) (lf 3162383))) (node (node (lf 12550627475) (lf 117658348077100) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 9298194940028278063156) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 1022431474957811738) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 7305658333195195957270) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1613957) (lf 3391869) (lf 1153018272636338212) (lf 1613957)) (node (lf 55528894341157) (lf 1144037461258649696) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 981896874993238092) (lf 13490512069) (lf 13490512069)) (node (lf 140753462198448) (lf 104466221916222) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 9961448974183116652550) (lf 126450682675205) (lf 990906279579484216) (lf 9961448974183116652550)) (node (lf 34637770711055) (lf 1144037459110920236) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698602707) (lf 1144037459110920276) (lf 14698602707) (lf 14698602707)) (node (lf 1711436586065756268) (lf 7674512144379207122956) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10256777044238889312262) (lf 125351037140999) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717107957911) (lf 1035951066443415598) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980386013) (lf 138001326915598) (lf 16980386013) (lf 16980386013)) (node (lf 3293463) (lf 5903633724897170210836) (lf 3293463) (lf 3293463))) (node (node (lf 10403094669) (lf 126454441230382) (lf 10403094669) (lf 10403094669)) (node (lf 139650796044470) (lf 9371864823832450269238) (lf 139650796044470) (lf 139650796044470)) (node (lf 127008761233574) (lf 1022424878290599968) (lf 127008761233574) (lf 127008761233574)) (node (lf 3293509) (lf 7305631313796454940698) (lf 3293509) (lf 3293509)))) (node (node (node (lf 335897) (lf 10604306478) (lf 120957285761060) (lf 335897)) (node (lf 88859811120682653817520134) (lf 981883680853491756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504387) (lf 9371909871923351961676) (lf 14698504387) (lf 14698504387)) (node (lf 2056437) (lf 15235252328) (lf 2056437) (lf 2056437))) (node (node (lf 2214731789) (lf 1135006071070359604) (lf 120960239239248) (lf 2214731789)) (node (lf 3691405347) (lf 100060793061422) (lf 3691405347) (lf 3691405347)) (node (lf 5973401671) (lf 9372081014206750490710) (lf 5973401671) (lf 5973401671)) (node (lf 140754603163838) (lf 990888684440387596) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 1677910037) (lf 1135026961925505114) (lf 1677910037) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 8043618184630142189620) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510288929) (lf 138001326964756) (lf 6510288929) (lf 6510288929)) (node (lf 3227941) (lf 990879888884105236) (lf 3227941) (lf 3227941))) (node (node (lf 846764701211852940) (lf 1008906382693105718) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13624713411) (lf 9298122883533751631926) (lf 13624713411) (lf 13624713411)) (node (lf 614443) (lf 103365099675684) (lf 614443) (lf 614443)) (node (lf 3424597) (lf 140752253567002) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 891816091050360864) (lf 548875)) (node (lf 855771900802154638) (lf 10603888718) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1026930679425286276) (lf 8486421110491804434490) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693613) (lf 124805710676006) (lf 7315693613) (lf 7315693613))) (node (node (lf 1138699) (lf 102263507337260) (lf 855787295105073200) (lf 1138699)) (node (lf 11342766245) (lf 1026932871938015276) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132676) (lf 1144031961552699470) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007221) (lf 124807858159686) (lf 2007221) (lf 2007221))) (node (node (lf 3422724115) (lf 1144016568860000314) (lf 7969930296323065118788) (lf 3422724115)) (node (lf 103916265447603) (lf 981896874993221678) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332287332377) (lf 15235252347) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 6051252710184853962766) (lf 3383707) (lf 3383707))) (node (node (lf 7969822190145161576596) (lf 1144040757645852677) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911211163) (lf 8265105214304626065460) (lf 105015911211163) (lf 105015911211163)) (node (lf 827491) (lf 1022431474689376278) (lf 827491) (lf 827491)) (node (lf 3391797) (lf 990896381558767636) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3285391) (lf 120957017325600) (lf 1335443)) (node (lf 3422871587) (lf 1026938373388664918) (lf 3422871587) (lf 3422871587)) (node (lf 1035945575395639430) (lf 9371909862027747311674) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449731119) (lf 140754334122032) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 98965106622510) (lf 1153035865627951152) (lf 1155085)) (node (lf 102266058326154) (lf 1008923970718318636) (lf 102266058326154) (lf 102266058326154)) (node (lf 12396644407632502259728) (lf 981902372551442516) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140753864687800) (lf 17181728988) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 10182836929063844724740) (lf 123154362794062) (lf 120960775422040) (lf 10182836929063844724740)) (node (lf 9002857885867424645268) (lf 138546787287086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510733439131) (lf 1022424876948422668) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293455) (lf 140750105985038) (lf 3293455) (lf 3293455))) (node (node (lf 14698373275) (lf 126454441230380) (lf 14698373275) (lf 14698373275)) (node (lf 4228309039) (lf 837769591886659638) (lf 4228309039) (lf 4228309039)) (node (lf 1099008066820260004) (lf 138003474497562) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522875) (lf 1153022669743390742) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3506557) (lf 1153022670682914852) (lf 581639)) (node (lf 125906229436579) (lf 1135033560538775654) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270277) (lf 963882476215369804) (lf 14564270277) (lf 14564270277)) (node (lf 140753327751344) (lf 124807724630084) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 9961593105863866925062) (lf 139647037456430) (lf 882809993186279486) (lf 9961593105863866925062)) (node (lf 91277957943850287122137102) (lf 1144052852273938476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698569875) (lf 1144040757645852756) (lf 14698569875) (lf 14698569875)) (node (lf 1711436586065756268) (lf 846764700271378444) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 118208171548823) (lf 139647037456468) (lf 118208171548823) (lf 118208171548823)) (node (lf 100617327796375) (lf 1135032458745249838) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510305359) (lf 1130517865209397262) (lf 6510305359) (lf 6510305359)) (node (lf 3244315) (lf 990874391325884436) (lf 3244315) (lf 3244315))) (node (node (lf 14832328845) (lf 98966650339380) (lf 14832328845) (lf 14832328845)) (node (lf 4228325425) (lf 1008906378532208694) (lf 4228325425) (lf 4228325425)) (node (lf 1621353597059760168) (lf 1130517866417356832) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3227975) (lf 846773497304055834) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1106053) (lf 10604290126) (lf 7969786164642314584102) (lf 1106053)) (node (lf 819747502366670982) (lf 1144013269854748716) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535388921925) (lf 8486511192379956658252) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056419) (lf 17181925564) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 1144013270459334708) (lf 118759873118296) (lf 5436088337)) (node (lf 12550840499) (lf 1035927976698888238) (lf 12550840499) (lf 12550840499)) (node (lf 5839151127) (lf 9371954915616207143002) (lf 5839151127) (lf 5839151127)) (node (lf 2105599) (lf 936852085981970444) (lf 2105599) (lf 2105599))) (node (node (lf 2214797333) (lf 1026943867054456839) (lf 2214797333) (lf 2214797333)) (node (lf 12416639145) (lf 7896125296833490157620) (lf 12416639145) (lf 12416639145)) (node (lf 123709890961617) (lf 1022435872601735188) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211559) (lf 7305649324896429572116) (lf 3211559) (lf 3211559))) (node (node (lf 990895282450497676) (lf 102265185222714) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14161633475) (lf 8486484158687564480566) (lf 14161633475) (lf 14161633475)) (node (lf 2056429) (lf 1022431475628900388) (lf 2056429) (lf 2056429)) (node (lf 3211609) (lf 738678306798600224) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 103364831281184) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 125354929586254) (lf 6509830161) (lf 6509830161)) (node (lf 56630687948871) (lf 981886979388588090) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941733) (lf 124807187660848) (lf 1941733) (lf 1941733))) (node (node (lf 5033271307) (lf 119855827861548) (lf 972880885416919088) (lf 5033271307)) (node (lf 12416524453) (lf 119852807864364) (lf 12416524453) (lf 12416524453)) (node (lf 8707854107422429315212) (lf 1135026961187029070) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800679) (lf 124809335406672) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 963882479503720524) (lf 140752253911108) (lf 10403094675)) (node (lf 99517816152213) (lf 5637783598) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691792317210304249880) (lf 1022399588180606988) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260681) (lf 6493992582353198022670) (lf 3260681) (lf 3260681))) (node (node (lf 1270046982567772170) (lf 1144052852743716988) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227824150619963546) (lf 8265123228703135580212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876195) (lf 124804636934166) (lf 1876195) (lf 1876195)) (node (lf 3522869) (lf 120956212019220) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1089541) (lf 3424627) (lf 7674593222366639472676) (lf 1089541)) (node (lf 12013838499) (lf 1008926173902405722) (lf 12013838499) (lf 12013838499)) (node (lf 5973286983) (lf 9371927876426256826426) (lf 5973286983) (lf 5973286983)) (node (lf 17248936145) (lf 1022424879901212728) (lf 17248936145) (lf 17248936145))) (node (node (lf 9887652990688889487364) (lf 102263641554990) (lf 140752253747248) (lf 9887652990688889487364)) (node (lf 11068532859376786292772) (lf 1144031961552699436) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027432081) (lf 1008926169741606996) (lf 14027432081) (lf 14027432081)) (node (lf 1040507) (lf 6051171644292049518604) (lf 1040507) (lf 1040507))) (node (node (lf 10268876947) (lf 139646903238734) (lf 10268876947) (lf 10268876947)) (node (lf 65425170178103) (lf 1035945568885194798) (lf 65425170178103) (lf 65425170178103)) (node (lf 1126020867820175514) (lf 1022435872064864268) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3227925) (lf 1153029266276384782) (lf 3227925) (lf 3227925))) (node (node (lf 120407194820747) (lf 100066161770542) (lf 120407194820747) (lf 120407194820747)) (node (lf 69823216705591) (lf 9297996782744185028662) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 1022408385615937568) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 972880883672088598) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1630343) (lf 3408255) (lf 140750106165284) (lf 1630343)) (node (lf 8412526037914533249156) (lf 102258474074156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 1035940071327039564) (lf 5302231115) (lf 5302231115)) (node (lf 958515) (lf 124808529936464) (lf 958515) (lf 958515))) (node (node (lf 79174434898054) (lf 98961684070407) (lf 120959031279678) (lf 79174434898054)) (node (lf 3288703017) (lf 981883680853491758) (lf 3288703017) (lf 3288703017)) (node (lf 64327403610181) (lf 9371927891819419615318) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445872513900345131196) (lf 6125057699778824273932) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118209782145171) (lf 1008923973335646294) (lf 118209782145171) (lf 118209782145171)) (node (lf 828762948696850582) (lf 819754093865517108) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8523620431) (lf 140754333843470) (lf 8523620431) (lf 8523620431)) (node (lf 3211553) (lf 6493947549655459119124) (lf 3211553) (lf 3211553))) (node (node (lf 14832378005) (lf 1008905283181477940) (lf 14832378005) (lf 14832378005)) (node (lf 175926021652528) (lf 963870381587464246) (lf 175926021652528) (lf 175926021652528)) (node (lf 1621353596925313064) (lf 138003474546720) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3440973) (lf 936852086921494554) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1646727) (lf 119857371734106) (lf 1153022670817132582) (lf 1646727)) (node (lf 1035927981061849222) (lf 1008906378532012076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162573) (lf 9371981929517390020684) (lf 59928820162573) (lf 59928820162573)) (node (lf 1859763) (lf 124807321288766) (lf 1859763) (lf 1859763))) (node (node (lf 11879456911) (lf 1026920779524898870) (lf 7305793463174249873470) (lf 11879456911)) (node (lf 12282388643) (lf 102259816349742) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748167) (lf 9371981937213971415130) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249050849) (lf 855760901994168332) (lf 17249050849) (lf 17249050849))) (node (node (lf 5972959257) (lf 1144037459110920197) (lf 5972959257) (lf 5972959257)) (node (lf 833265998702641304) (lf 9371864822732938641460) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709890896033) (lf 140752723279892) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326247) (lf 990888684977258516) (lf 3326247) (lf 3326247))) (node (node (lf 105014166282395) (lf 1008908581716361274) (lf 105014166282395) (lf 105014166282395)) (node (lf 46734412161093) (lf 8486511180285328752694) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056431) (lf 140752723410980) (lf 2056431) (lf 2056431)) (node (lf 3359067) (lf 846773497706709024) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3244383) (lf 1153018272367902752) (lf 548869)) (node (lf 105014032031895) (lf 112160789872716) (lf 105014032031895) (lf 105014032031895)) (node (lf 97926681079912863791333380) (lf 9371981917422762115126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056395) (lf 1022421580158320678) (lf 2056395) (lf 2056395))) (node (node (lf 1253521) (lf 126454441484390) (lf 7231979452087373643814) (lf 1253521)) (node (lf 7046766631) (lf 1026922976333217836) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082829) (lf 138546787287118) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389566549) (lf 124807723941956) (lf 8389566549) (lf 8389566549))) (node (node (lf 11879587985) (lf 102263641718842) (lf 990906279982137406) (lf 11879587985)) (node (lf 1482805) (lf 1026922976333217838) (lf 1482805) (lf 1482805)) (node (lf 118761685926038) (lf 9371981940512506298464) (lf 118761685926038) (lf 118761685926038)) (node (lf 3195139) (lf 140752253452300) (lf 3195139) (lf 3195139))) (node (node (lf 14563877015) (lf 1135032459349426276) (lf 14563877015) (lf 14563877015)) (node (lf 11585104749883086422042) (lf 1144013269854961716) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 141302345375905) (lf 1022413882503069718) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522861) (lf 990893083023835156) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1138823) (lf 3309929) (lf 1153025968949411872) (lf 1138823)) (node (lf 123705863954585) (lf 119857371365460) (lf 123705863954585) (lf 123705863954585)) (node (lf 98531217821735768159698950) (lf 963872580610719802) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980484301) (lf 1022431476434206768) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624254603) (lf 126452763508780) (lf 1153025970023153712) (lf 13624254603)) (node (lf 3020251171) (lf 117653516222508) (lf 3020251171) (lf 3020251171)) (node (lf 5436465167) (lf 1144037459110920270) (lf 5436465167) (lf 5436465167)) (node (lf 7986667575) (lf 140754334384208) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1144026463994478599) (lf 990910678565584966) (lf 14161207443)) (node (lf 134702591025301) (lf 126450682937390) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272265) (lf 1022408384273760268) (lf 15101272265) (lf 15101272265)) (node (lf 3244301) (lf 846773496498749454) (lf 3244301) (lf 3244301))) (node (node (lf 10671579275) (lf 100066161770540) (lf 10671579275) (lf 10671579275)) (node (lf 16980091067) (lf 9298167918430513791028) (lf 16980091067) (lf 16980091067)) (node (lf 57731139018789) (lf 124807187480602) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309881) (lf 846764700942467094) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1155205) (lf 3187075) (lf 7305703376888051138596) (lf 1155205)) (node (lf 29140078338083) (lf 1026943870946803808) (lf 29140078338083) (lf 29140078338083)) (node (lf 5973352521) (lf 9298194943326812946490) (lf 5973352521) (lf 5973352521)) (node (lf 15906513073) (lf 138003474743352) (lf 15906513073) (lf 15906513073))) (node (node (lf 918813498284261508) (lf 119855827861550) (lf 1153025970560024632) (lf 918813498284261508)) (node (lf 26941189316623) (lf 1026943867054456876) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 1026943867054456916) (lf 5839167571) (lf 5839167571)) (node (lf 2056411) (lf 6051198665889813790732) (lf 2056411) (lf 2056411))) (node (node (lf 10256632912558071889926) (lf 119852807913479) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407855638) (lf 1135026961187029038) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853197) (lf 1022408384407977998) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 1153040261392826382) (lf 3211543) (lf 3211543))) (node (node (lf 10805797005) (lf 117658348077102) (lf 10805797005) (lf 10805797005)) (node (lf 140200551866527) (lf 8043699250522946633782) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407143297191) (lf 124807187529760) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195205) (lf 140752253534230) (lf 3195205) (lf 3195205)))) (node (node (node (lf 204817) (lf 138547391594503) (lf 990900780679086116) (lf 204817)) (node (lf 56628540203047) (lf 138546786975788) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 8412679180088710447180) (lf 13758980291) (lf 13758980291)) (node (lf 811059) (lf 15235514556) (lf 811059) (lf 811059))) (node (node (lf 2214731791) (lf 1035926877187244037) (lf 972886383780364358) (lf 2214731791)) (node (lf 3691421747) (lf 1144013269854748718) (lf 3691421747) (lf 3691421747)) (node (lf 12544308434414017740820) (lf 9371972927815693402198) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902529086) (lf 738667311682322444) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7896026205551489900678) (lf 1144031962157006934) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655849) (lf 9297978767246163886132) (lf 3825655849) (lf 3825655849)) (node (lf 1576329145255379022) (lf 1022413882368851988) (lf 1576329145255379022) (lf 1576329145255379022)) (node (lf 3424547) (lf 7010483405318030360596) (lf 3424547) (lf 3424547))) (node (node (lf 14832279693) (lf 100066161967158) (lf 14832279693) (lf 14832279693)) (node (lf 4765294659) (lf 1144014369366638646) (lf 4765294659) (lf 4765294659)) (node (lf 909411) (lf 1022408385884373028) (lf 909411) (lf 909411)) (node (lf 3260753) (lf 855768598575562778) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 1153022670414479392) (lf 548871)) (node (lf 720663361889681550) (lf 1008918477321011276) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 125907840344261) (lf 7896125300132025040954) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941613) (lf 1130517866820010022) (lf 1941613) (lf 1941613))) (node (node (lf 1646745) (lf 8925855788) (lf 846777896827027504) (lf 1646745)) (node (lf 3825606697) (lf 963882476215304236) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301325) (lf 1026938369496236110) (lf 121510062301325) (lf 121510062301325)) (node (lf 7852433461) (lf 1022435875957178438) (lf 7852433461) (lf 7852433461))) (node (node (lf 1204243) (lf 1008908580172857402) (lf 7674737355146901635140) (lf 1204243)) (node (lf 11363716797751741530132) (lf 112155421147182) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1777753) (lf 9372081023002843512934) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 6124994650483552600078) (lf 3416479) (lf 3416479))) (node (node (lf 12416458905) (lf 1144039658738401380) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 1026919677798547508) (lf 105016045559963) (lf 105016045559963)) (node (lf 1153045214162190496) (lf 138001326981142) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3457327) (lf 120958896734228) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3457387) (lf 1153035864554209312) (lf 1204363)) (node (lf 2617548835) (lf 139648580960340) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 1144016568389894202) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927727) (lf 140749300326448) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 139646432804871) (lf 1153030368069730352) (lf 11476885643)) (node (lf 3959775243) (lf 126450682986540) (lf 3959775243) (lf 3959775243)) (node (lf 53331750412365) (lf 1135033558256894030) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248755897) (lf 140752723837016) (lf 17248755897) (lf 17248755897))) (node (node (lf 1220629) (lf 117656804573262) (lf 972891875701358672) (lf 1220629)) (node (lf 9002857885867424759956) (lf 119852807913518) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107521051) (lf 124807187365900) (lf 6107521051) (lf 6107521051)) (node (lf 3211535) (lf 936852086116188174) (lf 3211535) (lf 3211535))) (node (node (lf 14698111123) (lf 119857371365420) (lf 14698111123) (lf 14698111123)) (node (lf 4228341815) (lf 9371981916323250487348) (lf 4228341815) (lf 4228341815)) (node (lf 130307497435301) (lf 1130517866014703642) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440955) (lf 1153012774138593302) (lf 3440955) (lf 3440955)))) (node (node (node (lf 122887) (lf 3416479) (lf 846777896021721124) (lf 122887)) (node (lf 88253503491431971867082756) (lf 1035953269224816740) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399367) (lf 1008918473160114252) (lf 14027399367) (lf 14027399367)) (node (lf 130857723101360) (lf 124807321976894) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 9961593089371192508422) (lf 126452763508782) (lf 120958627938360) (lf 9961593089371192508422)) (node (lf 91276186993368266130636814) (lf 1135032458745249836) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430134467) (lf 1035953265466703956) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065756268) (lf 846759202713157644) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 87421443301523) (lf 126450682986501) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015777091751) (lf 1135030259721961518) (lf 105015777091751) (lf 105015777091751)) (node (lf 16980353229) (lf 1022421578547707918) (lf 16980353229) (lf 16980353229)) (node (lf 3326231) (lf 846759203250028564) (lf 3326231) (lf 3326231))) (node (node (lf 12684845205) (lf 138549069316142) (lf 12684845205) (lf 12684845205)) (node (lf 1144019321196298398) (lf 100061195911222) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1071983720075411622) (lf 1022425977802244128) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342661) (lf 7969714100451206758426) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598041) (lf 98966650789940) (lf 140752253648932) (lf 598041)) (node (lf 88859811120685952419553286) (lf 1008905279020367916) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698504331) (lf 8265123241897275113548) (lf 14698504331) (lf 14698504331)) (node (lf 2007267) (lf 17181409379) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 1144013269854748677) (lf 114361826607184) (lf 3288473613)) (node (lf 3959840803) (lf 100061195714606) (lf 3959840803) (lf 3959840803)) (node (lf 7986683991) (lf 8412724223781565628506) (lf 7986683991) (lf 7986683991)) (node (lf 140204511707326) (lf 1153018271025725452) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 2214797335) (lf 1144034160575987717) (lf 2214797335) (lf 2214797335)) (node (lf 101717107974313) (lf 9371783757939645825076) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510223393) (lf 1022424877485293588) (lf 6510223393) (lf 6510223393)) (node (lf 3260709) (lf 1153009475469443092) (lf 3260709) (lf 3260709))) (node (node (lf 990879889287708812) (lf 1135007172259708982) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14161584323) (lf 9371909859828724056118) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133264657432618) (lf 124807187562532) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473749) (lf 6125057710773940551712) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 936852087324147744) (lf 286739)) (node (lf 855771350710796430) (lf 117658348077134) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026932878448541828) (lf 9371864826031473524794) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8389501005) (lf 140752723427366) (lf 8389501005) (lf 8389501005))) (node (node (lf 1006739467) (lf 8926167084) (lf 882808892869345328) (lf 1006739467)) (node (lf 11879653543) (lf 1144026463994478636) (lf 11879653543) (lf 11879653543)) (node (lf 8117504253868195217548) (lf 1008926169741606990) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980549861) (lf 140752723689542) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812127763) (lf 1144016568994218042) (lf 936856481612562500) (lf 1812127763)) (node (lf 101716973740197) (lf 1008918473160097838) (lf 101716973740197) (lf 101716973740197)) (node (lf 103971162662587912732344344) (lf 124809066274904) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178761) (lf 6493974567954688507918) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 1144040758115811430) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 8486466143189543338036) (lf 102816351084699) (lf 102816351084699)) (node (lf 843875) (lf 1130517865746268182) (lf 843875) (lf 843875)) (node (lf 3424565) (lf 1153029266679037972) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3482023) (lf 140752253616160) (lf 1597587)) (node (lf 87650737709102135901454371) (lf 1035945572643422294) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1646665) (lf 8265123232001670463546) (lf 1646665) (lf 1646665)) (node (lf 1958119) (lf 103366441852984) (lf 1958119) (lf 1958119))) (node (node (lf 42332338626571) (lf 100064484048942) (lf 990910677089189936) (lf 42332338626571)) (node (lf 24741897609229) (lf 1026938369496236076) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632368042000) (lf 1026938369496236116) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16376332472) (lf 17181925596) (lf 16376332472) (lf 16376332472))) (node (node (lf 10182981044251920580612) (lf 138547391594574) (lf 140752254074968) (lf 10182981044251920580612)) (node (lf 1499191) (lf 139646433132590) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1022425976460066828) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 7305766415188206534670) (lf 3326223) (lf 3326223))) (node (node (lf 102815008776339) (lf 138549069316140) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341879) (lf 7896044233139708969014) (lf 8523341879) (lf 8523341879)) (node (lf 1062975421309026468) (lf 124804905369626) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3350935) (lf 855787293360242710) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171591) (lf 3539325) (lf 855787294299766820) (lf 1171591)) (node (lf 125906229469349) (lf 1144040759793533030) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564335817) (lf 981896874993287244) (lf 14564335817) (lf 14564335817)) (node (lf 974965) (lf 138001864163396) (lf 974965) (lf 974965))) (node (node (lf 87420906365067) (lf 819754097288069172) (lf 891817192441036862) (lf 87420906365067)) (node (lf 1450033) (lf 819754091852234798) (lf 1450033) (lf 1450033)) (node (lf 981902380672499858) (lf 1144052852273938516) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 208915598835820) (lf 7674566187574735667212) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 118209782161559) (lf 981902375437156438) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 1144039658134208558) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523620443) (lf 124809334865934) (lf 8523620443) (lf 8523620443)) (node (lf 3277083) (lf 1153003977911222292) (lf 3277083) (lf 3277083))) (node (node (lf 14832607387) (lf 98966650388532) (lf 14832607387) (lf 14832607387)) (node (lf 4228325409) (lf 1026920777310126134) (lf 4228325409) (lf 4228325409)) (node (lf 13282128667113555558440) (lf 1022435873407041568) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260743) (lf 1153018271965249562) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1187975) (lf 10604306510) (lf 792724800862027814) (lf 1187975)) (node (lf 1035920284480454790) (lf 837769590141796396) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388921869) (lf 9298167931624653324364) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056403) (lf 1022424880303865918) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 100064484245558) (lf 140751985410136) (lf 5436219409)) (node (lf 12148170915) (lf 1135007169977434158) (lf 12148170915) (lf 12148170915)) (node (lf 5839052823) (lf 8486529214475047567450) (lf 5839052823) (lf 5839052823)) (node (lf 17249067233) (lf 972880883000999948) (lf 17249067233) (lf 17249067233))) (node (node (lf 3825410069) (lf 1026943869403299936) (lf 3825410069) (lf 3825410069)) (node (lf 12416639129) (lf 8043699249423435006004) (lf 12416639129) (lf 12416639129)) (node (lf 141302345474265) (lf 124809334915092) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227943) (lf 738671709728833556) (lf 3227943) (lf 3227943))) (node (node (lf 990895282853150860) (lf 102265185271866) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 8338874188302428700867) (lf 9298140897932261146678) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941707) (lf 1022435873675477028) (lf 1941707) (lf 1941707)) (node (lf 3227993) (lf 1153011675298037792) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 140750106132512) (lf 1138821)) (node (lf 1297089471455625232) (lf 126454441230414) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98530627489893313900199942) (lf 1008908577555464250) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2072813) (lf 138001327194160) (lf 2072813) (lf 2072813))) (node (node (lf 1812062219) (lf 123151745122311) (lf 120958896963632) (lf 1812062219)) (node (lf 12416589993) (lf 123151745400876) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898083468) (lf 1144034160575987790) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800663) (lf 138003474939984) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 981896878013235276) (lf 140750642544708) (lf 12013707411)) (node (lf 103916265447589) (lf 117653516173358) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272279) (lf 1022401787203895308) (lf 15101272279) (lf 15101272279)) (node (lf 3293449) (lf 1153011674090078222) (lf 3293449) (lf 3293449))) (node (node (lf 1270064574753816586) (lf 1144052852273938439) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224218816401005428890) (lf 8412697181293080428596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892579) (lf 1022405086678351898) (lf 1892579) (lf 1892579)) (node (lf 3408183) (lf 140752253517844) (lf 3408183) (lf 3408183)))) (node (node (node (lf 106501) (lf 3473779) (lf 747687705076613156) (lf 106501)) (node (lf 11476983971) (lf 1026940572411920474) (lf 11476983971) (lf 11476983971)) (node (lf 7047028807) (lf 8486511182484352008250) (lf 7047028807) (lf 7047028807)) (node (lf 17248936113) (lf 1022425979412856888) (lf 17248936113) (lf 17248936113))) (node (node (lf 9887797105876965343236) (lf 112159112134702) (lf 140749300367408) (lf 9887797105876965343236)) (node (lf 11068532859376786292748) (lf 1008926169741606956) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15101206729) (lf 1026940568519524436) (lf 15101206729) (lf 15101206729)) (node (lf 1007707) (lf 6493893502061884063756) (lf 1007707) (lf 1007707))) (node (node (lf 12147925139) (lf 139646433083399) (lf 12147925139) (lf 12147925139)) (node (lf 31339772698647) (lf 1135024762163740718) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224362949183415074970) (lf 124809334849548) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277077) (lf 990900779202691086) (lf 3277077) (lf 3277077))) (node (node (lf 120409073901723) (lf 102265185058862) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705583) (lf 9371783759039157452854) (lf 69823216705583) (lf 69823216705583)) (node (lf 65427989127207) (lf 1022413883174158368) (lf 65427989127207) (lf 65427989127207)) (node (lf 3522881) (lf 140750106050582) (lf 3522881) (lf 3522881)))) (node (node (node (lf 204807) (lf 3441023) (lf 990896382632509476) (lf 204807)) (node (lf 1026919682161262724) (lf 5234868268) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6107537483) (lf 1135019264605585484) (lf 6107537483) (lf 6107537483)) (node (lf 974947) (lf 138002669469776) (lf 974947) (lf 974947))) (node (node (lf 86871083442310) (lf 963869285229969460) (lf 104466221957182) (lf 86871083442310)) (node (lf 3288702993) (lf 1008905279020367918) (lf 3288702993) (lf 3288702993)) (node (lf 48933972254741) (lf 8412724221582542372950) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445872513900345000124) (lf 846766899294666764) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782210711) (lf 1026938371710943318) (lf 118209782210711) (lf 118209782210711)) (node (lf 855784546461073558) (lf 7896026217641687826484) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6107619407) (lf 1022405086275698708) (lf 6107619407) (lf 6107619407)) (node (lf 3244321) (lf 6789095454835348815892) (lf 3244321) (lf 3244321))) (node (node (lf 12684894349) (lf 1035926880945750068) (lf 12684894349) (lf 12684894349)) (node (lf 175926021652512) (lf 981884780365381686) (lf 175926021652512) (lf 175926021652512)) (node (lf 909421) (lf 124805308022816) (lf 909421) (lf 909421)) (node (lf 3457357) (lf 972880883940524058) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1187973) (lf 123155906601056) (lf 855787294433984550) (lf 1187973)) (node (lf 1384489) (lf 1026920777309929516) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386436) (lf 9372081008709192351820) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1728691) (lf 1022425980218163268) (lf 1728691) (lf 1728691))) (node (node (lf 14026940559) (lf 1035927978779656246) (lf 990899682912272446) (lf 14026940559)) (node (lf 12282388627) (lf 102260219002926) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 9372081016405773746266) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249050849) (lf 7674728317161321299980) (lf 17249050849) (lf 17249050849))) (node (node (lf 5973155865) (lf 1144037459580928096) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 98961684283444) (lf 1531963) (lf 1531963)) (node (lf 141302345474209) (lf 1022405086409916438) (lf 141302345474209) (lf 141302345474209)) (node (lf 3375405) (lf 1153018271562596372) (lf 3375405) (lf 3375405))) (node (node (lf 88521357582479) (lf 1026922980225876026) (lf 88521357582479) (lf 88521357582479)) (node (lf 55530505183301) (lf 9298167919530025418806) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958091) (lf 1022413883576811558) (lf 1958091) (lf 1958091)) (node (lf 3391835) (lf 7674638256163890004000) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 846777895753285664) (lf 90119)) (node (lf 105014032031887) (lf 112160789921868) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115941660810297348) (lf 9372080996614564446262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056363) (lf 1022424878693253158) (lf 2056363) (lf 2056363))) (node (node (lf 1384593) (lf 126454441500774) (lf 1153025969352065062) (lf 1384593)) (node (lf 3288670245) (lf 1144016568389681196) (lf 3288670245) (lf 3288670245)) (node (lf 121509793849541) (lf 139646433132622) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389566517) (lf 140752723673156) (lf 8389566517) (lf 8389566517))) (node (node (lf 14027071633) (lf 102263507550266) (lf 990910678028714046) (lf 14027071633)) (node (lf 29140480991253) (lf 1035930175722176558) (lf 29140480991253) (lf 29140480991253)) (node (lf 972895731106496662) (lf 9372081019704308629600) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227907) (lf 5682263785514463297550) (lf 3227907) (lf 3227907))) (node (node (lf 10805780629) (lf 1144039658134208517) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 963869282075836468) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1153045214430691536) (lf 1022418280549646358) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3359023) (lf 855787293226024980) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1204359) (lf 3342697) (lf 990899680899006496) (lf 1204359)) (node (lf 15100813457) (lf 123155906297940) (lf 15100813457) (lf 15100813457)) (node (lf 127008023060679) (lf 981886979388637242) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 1022435874480783408) (lf 1957999) (lf 1957999))) (node (node (lf 10403045515) (lf 138547391594540) (lf 7969876242132420296752) (lf 10403045515)) (node (lf 3959791659) (lf 119852807913516) (lf 3959791659) (lf 3959791659)) (node (lf 5302214671) (lf 1035953265466703950) (lf 5302214671) (lf 5302214671)) (node (lf 17248985305) (lf 124809335472216) (lf 17248985305) (lf 17248985305))) (node (node (lf 12013756563) (lf 1144026464598868044) (lf 972886378143219782) (lf 12013756563)) (node (lf 103915996881045) (lf 138546787237934) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272217) (lf 1022413881831981068) (lf 15101272217) (lf 15101272217)) (node (lf 3260685) (lf 1153018271159943182) (lf 3260685) (lf 3260685))) (node (node (lf 12550660251) (lf 10603839532) (lf 12550660251) (lf 12550660251)) (node (lf 16980091061) (lf 9371954894725486215220) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280644) (lf 138001327013914) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326265) (lf 7969714098252183502870) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1220741) (lf 3219847) (lf 990888686051000356) (lf 1220741)) (node (lf 29140078370853) (lf 1035951070201561184) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047094345) (lf 9371981919621785370682) (lf 7047094345) (lf 7047094345)) (node (lf 17248690353) (lf 124806918635576) (lf 17248690353) (lf 17248690353))) (node (node (lf 1171471) (lf 125353251864622) (lf 990899682509619256) (lf 1171471)) (node (lf 34637904994319) (lf 1035951066443415596) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107603027) (lf 1035951066443415636) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 846758103201513484) (lf 2056379) (lf 2056379))) (node (node (lf 10256777027746147745798) (lf 123154362794068) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015777091763) (lf 1144034160575987758) (lf 105015777091763) (lf 105015777091763)) (node (lf 16980353243) (lf 1022413881966198798) (lf 16980353243) (lf 16980353243)) (node (lf 3227927) (lf 140752253468686) (lf 3227927) (lf 3227927))) (node (node (lf 12684894363) (lf 123155906297902) (lf 12684894363) (lf 12684894363)) (node (lf 140200551833759) (lf 8265060179407863906358) (lf 140200551833759) (lf 140200551833759)) (node (lf 130857387704518) (lf 138001327063072) (lf 130857387704518) (lf 130857387704518)) (node (lf 3227973) (lf 6789122479731647971354) (lf 3227973) (lf 3227973)))) (node (node (node (lf 335889) (lf 139646903238663) (lf 990910676283883556) (lf 335889)) (node (lf 88858040197222780681601030) (lf 139646432821292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698520779) (lf 8486466156383682871372) (lf 14698520779) (lf 14698520779)) (node (lf 679987) (lf 16846127292) (lf 679987) (lf 679987))) (node (node (lf 3288473615) (lf 1035926879268028468) (lf 140750777450566) (lf 3288473615)) (node (lf 3959857203) (lf 837769590141796398) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486509076) (lf 9298194958719975735382) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 140754603163886) (lf 846773496364531724) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 7896026205551422750854) (lf 1008926172358901850) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825639465) (lf 9371765743541136310324) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 103364025933844) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 7674566191972782178324) (lf 3178789) (lf 3178789))) (node (node (lf 14832607381) (lf 100066162016310) (lf 14832607381) (lf 14832607381)) (node (lf 97322144410151951708749891) (lf 8412679167994082541622) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 909355) (lf 1022413883442593828) (lf 909355) (lf 909355)) (node (lf 3342673) (lf 1153029267081691162) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155659) (lf 3375461) (lf 855787294031331360) (lf 155659)) (node (lf 855771900802187414) (lf 1135019266887614540) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 918844288368394372) (lf 8043699252721969889338) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8389501029) (lf 1022435873809694758) (lf 8389501029) (lf 8389501029))) (node (node (lf 1646761) (lf 9060073516) (lf 828759095439196208) (lf 1646761)) (node (lf 7046832169) (lf 981896874993221676) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323533) (lf 1035945568885194830) (lf 130306155323533) (lf 130306155323533)) (node (lf 2072821) (lf 124809335324742) (lf 2072821) (lf 2072821))) (node (node (lf 1543675923) (lf 1026922978548154426) (lf 891820485338775620) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 112155823800366) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287348821) (lf 124805710831654) (lf 53332287348821) (lf 53332287348821)) (node (lf 3514795) (lf 1153003977508569102) (lf 3514795) (lf 3514795))) (node (node (lf 14563942553) (lf 1135033558256893957) (lf 14563942553) (lf 14563942553)) (node (lf 103916399648939) (lf 1144013269855010868) (lf 103916399648939) (lf 103916399648939)) (node (lf 9445746396616225063072) (lf 1022424877619511318) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3309873) (lf 140750106034196) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335435) (lf 3506539) (lf 990910676015448096) (lf 1335435)) (node (lf 2885984291) (lf 981902377114878038) (lf 2885984291) (lf 2885984291)) (node (lf 8486466154191170060422) (lf 8265105217603160948794) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735119) (lf 140752723509296) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624369291) (lf 139647037456428) (lf 7969930285327948841008) (lf 13624369291)) (node (lf 12550758563) (lf 139646433132588) (lf 12550758563) (lf 12550758563)) (node (lf 101553310987325458780586000) (lf 1144040757645852750) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17181868248) (lf 15235514472) (lf 17181868248) (lf 17181868248))) (node (node (lf 46732801122323) (lf 119852807864325) (lf 1153040265822011472) (lf 46732801122323)) (node (lf 9002839869819446395028) (lf 123151745450030) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696388194831515674) (lf 138001326899212) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 972880883135217678) (lf 3244303) (lf 3244303))) (node (node (lf 12550627467) (lf 123155906297900) (lf 12550627467) (lf 12550627467)) (node (lf 4228341807) (lf 9372080995515052818484) (lf 4228341807) (lf 4228341807)) (node (lf 134705543946405) (lf 1022435873004388378) (lf 134705543946405) (lf 134705543946405)) (node (lf 3473723) (lf 846773497035620374) (lf 3473723) (lf 3473723)))) (node (node (node (lf 188423) (lf 3441021) (lf 990893084097576996) (lf 188423)) (node (lf 88255274414891845003001860) (lf 1135032461027147876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270279) (lf 1135019264605536332) (lf 14564270279) (lf 14564270279)) (node (lf 1153052362329948336) (lf 138001461510206) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 81605370723237347941498886) (lf 138547391594542) (lf 140752253812792) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 1144039658134208556) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1144039658134208596) (lf 14430134419) (lf 14430134419)) (node (lf 208915598884980) (lf 6051252709085342334988) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 118207768879251) (lf 138547391594580) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091735) (lf 1144037459110920238) (lf 105015777091735) (lf 105015777091735)) (node (lf 1135030266232520908) (lf 1022424877082640398) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3162395) (lf 7010438369321756573716) (lf 3162395) (lf 3162395))) (node (node (lf 14832328853) (lf 139648580960302) (lf 14832328853) (lf 14832328853)) (node (lf 139650796044446) (lf 963870381587415094) (lf 139650796044446) (lf 139650796044446)) (node (lf 57731273498697) (lf 1130512368859136032) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162439) (lf 1153009475872096282) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598057) (lf 112160789856261) (lf 6789194543922755797030) (lf 598057)) (node (lf 127005875314855) (lf 1026919677798285356) (lf 127005875314855) (lf 127005875314855)) (node (lf 981896882577490058) (lf 9298140910026889052236) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007251) (lf 17181728956) (lf 2007251) (lf 2007251))) (node (node (lf 5435957261) (lf 1144013270325116980) (lf 140751448539216) (lf 5435957261)) (node (lf 3959840787) (lf 981884780365135918) (lf 3959840787) (lf 3959840787)) (node (lf 5973401623) (lf 8486511200076538052698) (lf 5973401623) (lf 5973401623)) (node (lf 17249067261) (lf 990893082486964236) (lf 17249067261) (lf 17249067261))) (node (node (lf 3825410071) (lf 1144034160575987719) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974297) (lf 918833285265195060) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287299617) (lf 1022431474555158548) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309861) (lf 6125057704176870785044) (lf 3309861) (lf 3309861))) (node (node (lf 990895282853200020) (lf 1144014371514466358) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 13624729795) (lf 8265123229802647207990) (lf 13624729795) (lf 13624729795)) (node (lf 1958125) (lf 1022424878559035428) (lf 1958125) (lf 1958125)) (node (lf 3490133) (lf 846766900636844064) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3539301) (lf 972880884343177248) (lf 548883)) (node (lf 1318945) (lf 119857371365454) (lf 1318945) (lf 1318945)) (node (lf 1026932878649892996) (lf 102260219166778) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8389500973) (lf 1022418282294476848) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812045835) (lf 117656670355500) (lf 891816092124102704) (lf 1812045835)) (node (lf 12416524455) (lf 5637783596) (lf 12416524455) (lf 12416524455)) (node (lf 8707800064226900869260) (lf 1026940568519524430) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980549813) (lf 1022435876628267088) (lf 16980549813) (lf 16980549813))) (node (node (lf 3422773267) (lf 112159112200268) (lf 972885278631592004) (lf 3422773267)) (node (lf 101716973740181) (lf 1135019264605519918) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691760790363645214744) (lf 1022395190134030348) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211529) (lf 846764700405596174) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 1144040757645852679) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150620029098) (lf 9298122882434240004148) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 811075) (lf 1022435872735952918) (lf 811075) (lf 811075)) (node (lf 3473717) (lf 7969930269934786052116) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3359091) (lf 6494001601647080685604) (lf 1597603)) (node (lf 11208532131) (lf 1135024764445753430) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 8412697184591615311930) (lf 4899528773) (lf 4899528773)) (node (lf 2089199) (lf 124807187726392) (lf 2089199) (lf 2089199))) (node (node (lf 42334217674763) (lf 100064618266670) (lf 972874283515314224) (lf 42334217674763)) (node (lf 26941055082509) (lf 1035945568885194796) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432137) (lf 1135024762163740756) (lf 14027432137) (lf 14027432137)) (node (lf 17181638840) (lf 17181728872) (lf 17181638840) (lf 17181638840))) (node (node (lf 83418980840614172431630340) (lf 138547525812302) (lf 17181671528) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 981902372551442478) (lf 34638441930791) (lf 34638441930791)) (node (lf 1126020867820241098) (lf 1022431474018287628) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3178773) (lf 7674701296663068655630) (lf 3178773) (lf 3178773))) (node (node (lf 120407194820755) (lf 139648580960300) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341871) (lf 8043618185729653817398) (lf 8523341871) (lf 8523341871)) (node (lf 1099004218327990436) (lf 140752723329050) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375425) (lf 891816090379272214) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1237127) (lf 3359103) (lf 882808892064038948) (lf 1237127)) (node (lf 810740302977712260) (lf 1144052854421438588) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 972891882211819716) (lf 1008918473160163404) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 958563) (lf 108864268427334) (lf 958563) (lf 958563))) (node (node (lf 711647915559436422) (lf 837768495663366196) (lf 936853188714823742) (lf 711647915559436422)) (node (lf 26941189365801) (lf 98961281417262) (lf 26941189365801) (lf 26941189365801)) (node (lf 48933972369477) (lf 8265123247394833252438) (lf 48933972369477) (lf 48933972369477)) (node (lf 141304224522429) (lf 990879888347234316) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 100615985488019) (lf 981902375571374166) (lf 100615985488019) (lf 100615985488019)) (node (lf 855785096552530086) (lf 1144040757645852718) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6510272591) (lf 138003474399246) (lf 6510272591) (lf 6510272591)) (node (lf 3293467) (lf 5903651739295679725588) (lf 3293467) (lf 3293467))) (node (node (lf 10805747853) (lf 963869286907691060) (lf 10805747853) (lf 10805747853)) (node (lf 4228259873) (lf 1135007169977630774) (lf 4228259873) (lf 4228259873)) (node (lf 13282128667113555558440) (lf 1130522264463933472) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3293511) (lf 7969822186842263846938) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1253511) (lf 117658348478550) (lf 1153018272770555942) (lf 1253511)) (node (lf 8486322021408760414342) (lf 100060793061420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 42336231399437) (lf 9371954907919625748556) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 1022431477373730878) (lf 2056371) (lf 2056371))) (node (node (lf 9731956877) (lf 100064484294710) (lf 17181671612) (lf 9731956877)) (node (lf 12148170899) (lf 1144014369366392878) (lf 12148170899) (lf 12148170899)) (node (lf 7986667543) (lf 9298185953719744233562) (lf 7986667543) (lf 7986667543)) (node (lf 17249067233) (lf 140750105968652) (lf 17249067233) (lf 17249067233))) (node (node (lf 5972893717) (lf 1135030260326170720) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 8265060178308352278580) (lf 12416622761) (lf 12416622761)) (node (lf 123709890961569) (lf 138003474448404) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260711) (lf 1153012774004375572) (lf 3260711) (lf 3260711))) (node (node (lf 88521357615255) (lf 963872585442574394) (lf 88521357615255) (lf 88521357615255)) (node (lf 1613893) (lf 9371927874227233570870) (lf 1613893) (lf 1613893)) (node (lf 1941675) (lf 124809335046180) (lf 1941675) (lf 1941675)) (node (lf 3277145) (lf 846768000148488224) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 7674701306558673305632) (lf 1204357)) (node (lf 10805829785) (lf 138549069316174) (lf 10805829785) (lf 10805829785)) (node (lf 98531217785703672605851654) (lf 1035930175722340410) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941709) (lf 1022421580829409328) (lf 1941709) (lf 1941709))) (node (node (lf 9597722763) (lf 125353251864620) (lf 103365905023024) (lf 9597722763)) (node (lf 828759099802173604) (lf 125351037091884) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436465223) (lf 1026943867054456910) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 124808529248336) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 1008918475777507404) (lf 990906280519008326) (lf 14161191059)) (node (lf 103916265447573) (lf 119852807864366) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622509721) (lf 1022405085738827788) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326217) (lf 846767998940528654) (lf 3326217) (lf 3326217))) (node (node (lf 1270064576834265106) (lf 1144052852877934716) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9224227823600260169882) (lf 8486484157588052852788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859779) (lf 1130491477735243802) (lf 1859779) (lf 1859779)) (node (lf 3424567) (lf 5903651740395191353366) (lf 3424567) (lf 3424567)))) (node (node (node (lf 172037) (lf 3539315) (lf 1153012775078117412) (lf 172037)) (node (lf 12013887651) (lf 1035947771666677850) (lf 12013887651) (lf 12013887651)) (node (lf 5436416069) (lf 9298167921729048674362) (lf 5436416069) (lf 5436416069)) (node (lf 16040730801) (lf 1022431476971077688) (lf 16040730801) (lf 16040730801))) (node (node (lf 9887797121270329483268) (lf 8926117934) (lf 855787295641944120) (lf 9887797121270329483268)) (node (lf 11068532857727317475340) (lf 1026940568519524396) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101206673) (lf 1035947767908483156) (lf 15101206673) (lf 15101206673)) (node (lf 1007675) (lf 846754804666581004) (lf 1007675) (lf 1007675))) (node (node (lf 12147957909) (lf 139647037456462) (lf 12147957909) (lf 12147957909)) (node (lf 34638307581975) (lf 1144031961552699438) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020317460381850) (lf 138003474382860) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293461) (lf 1153030365788028942) (lf 3293461) (lf 3293461))) (node (node (lf 120409073868947) (lf 112160789856302) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216672815) (lf 918834384776822838) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273252903) (lf 1022418281220735008) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 990896381692985366) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335879) (lf 3473791) (lf 7674728330355460833316) (lf 335879)) (node (lf 1026919682362613892) (lf 119852807602220) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5167996939) (lf 1144026463994544204) (lf 5167996939) (lf 5167996939)) (node (lf 974931) (lf 118759873077336) (lf 974931) (lf 974931))) (node (node (lf 86871016292486) (lf 1026919680013271092) (lf 140750240579646) (lf 86871016292486)) (node (lf 11215841098488869093392) (lf 1026919677798285358) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 64327135043605) (lf 9298167937122211463254) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445872513899808129212) (lf 7231862344203410636812) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6715326495144419672198) (lf 1026938371845161046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515577) (lf 8043600170231632674868) (lf 1515577) (lf 1515577)) (node (lf 8523571287) (lf 1130491477332590612) (lf 8523571287) (lf 8523571287)) (node (lf 3277089) (lf 846761402273316884) (lf 3277089) (lf 3277089))) (node (node (lf 14832377997) (lf 1135006072748081204) (lf 14832377997) (lf 14832377997)) (node (lf 175926021586976) (lf 1008906378532257846) (lf 175926021586976) (lf 175926021586976)) (node (lf 893027) (lf 137999447556128) (lf 893027) (lf 893027)) (node (lf 3490125) (lf 120958896783386) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1253509) (lf 123155906617440) (lf 972880884745830438) (lf 1253509)) (node (lf 2751782949) (lf 1144014369366392876) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386380) (lf 119852807913550) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1126034062429536434) (lf 1022431477776384068) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 10805715085) (lf 1135007170581987382) (lf 7674737351848366751806) (lf 10805715085)) (node (lf 12550824099) (lf 963872580610506798) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 9298185957018279116896) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105569) (lf 936825695286984716) (lf 2105569) (lf 2105569))) (node (node (lf 10268893333) (lf 1144037459110920199) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751532957909034) (lf 981883680853704756) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 141302345441489) (lf 1130491477466808342) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391789) (lf 7231952420594004721684) (lf 3391789) (lf 3391789))) (node (node (lf 105014166282391) (lf 1035930179480633402) (lf 105014166282391) (lf 105014166282391)) (node (lf 55531042054213) (lf 9371954895824997842998) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958059) (lf 1022418281623388198) (lf 1958059) (lf 1958059)) (node (lf 3473755) (lf 7969786161343779700768) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 7969822190140798730272) (lf 155655)) (node (lf 105014031999119) (lf 963882481047224396) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115943860034904068) (lf 918836583800078394) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1663147) (lf 1022425978204897318) (lf 1663147) (lf 1663147))) (node (node (lf 1646737) (lf 139648581017726) (lf 1153029267886997542) (lf 1646737)) (node (lf 3825541157) (lf 112155421147180) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301381) (lf 981902372551442510) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852564565) (lf 1022431477910601798) (lf 7852564565) (lf 7852564565))) (node (node (lf 14027202705) (lf 963872583899070522) (lf 1153040264614051902) (lf 14027202705)) (node (lf 31339638464533) (lf 1135009369000722478) (lf 31339638464533) (lf 31339638464533)) (node (lf 118761685827734) (lf 9371981942711529554020) (lf 118761685827734) (lf 118761685827734)) (node (lf 3260675) (lf 6789068429939049660430) (lf 3260675) (lf 3260675))) (node (node (lf 12416393365) (lf 1144039658604183652) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559987) (lf 981883680853753908) (lf 105016045559987) (lf 105016045559987)) (node (lf 1153045214430691488) (lf 103364160151574) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3408175) (lf 936852086518841364) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335431) (lf 3359083) (lf 1153029267484344352) (lf 1335431)) (node (lf 1008894837821472912) (lf 125354929586260) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 127008023044291) (lf 1008908577555513402) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523735143) (lf 124809335144496) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476787339) (lf 139646432804869) (lf 990899681972748336) (lf 11476787339)) (node (lf 3959808043) (lf 123151745450028) (lf 3959808043) (lf 3959808043)) (node (lf 5302181903) (lf 1135032458745249870) (lf 5302181903) (lf 5302181903)) (node (lf 17248985273) (lf 138003475005528) (lf 17248985273) (lf 17248985273))) (node (node (lf 14161240211) (lf 9060384846) (lf 140752253927494) (lf 14161240211)) (node (lf 6936804533563976614036) (lf 139646433083438) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008925627905540248) (lf 1022418279878557708) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326221) (lf 1153022669206519822) (lf 3326221) (lf 3326221))) (node (node (lf 14698143899) (lf 10603888684) (lf 14698143899) (lf 14698143899)) (node (lf 138551150198964) (lf 9371972909123995729972) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076773038304280612) (lf 1022424877887946778) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 990882088041611286) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1351813) (lf 3375485) (lf 792723701350400036) (lf 1351813)) (node (lf 55528894308389) (lf 1135030262003892320) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047159881) (lf 9372080998813587701818) (lf 7047159881) (lf 7047159881)) (node (lf 140753462198480) (lf 140752723574840) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 43433863536651) (lf 125353386082350) (lf 1153029269094957112) (lf 43433863536651)) (node (lf 61026184060943) (lf 1135030259721961516) (lf 61026184060943) (lf 61026184060943)) (node (lf 6107619411) (lf 1135030259721961556) (lf 6107619411) (lf 6107619411)) (node (lf 2072701) (lf 7231790286609372577804) (lf 2072701) (lf 2072701))) (node (node (lf 84023517546404981246148614) (lf 125353251864660) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 1026943867054456878) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305037) (lf 103363623280654) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 140747018665998) (lf 3277079) (lf 3277079))) (node (node (lf 14832378011) (lf 125354929586222) (lf 14832378011) (lf 14832378011)) (node (lf 105015844192414) (lf 8486421108292781178934) (lf 105015844192414) (lf 105015844192414)) (node (lf 130857387704486) (lf 1022421579755667488) (lf 130857387704486) (lf 130857387704486)) (node (lf 3260741) (lf 846764701210902554) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598033) (lf 10604290094) (lf 972867686445547556) (lf 598033)) (node (lf 88859811084653856798556166) (lf 918833285130780716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 9298122895628379537484) (lf 13758980235) (lf 13758980235)) (node (lf 111830139851395718072385586) (lf 12617318499) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957263) (lf 1035926879402246196) (lf 972891881338503248) (lf 5435957263)) (node (lf 3959873587) (lf 918834384642424878) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 9371981935014948159574) (lf 1761367) (lf 1761367)) (node (lf 1153061709118554302) (lf 7674638245168773726220) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1253401) (lf 1035947767908483077) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 837768491972378676) (lf 3825639449) (lf 3825639449)) (node (lf 6510288977) (lf 124807187431444) (lf 6510288977) (lf 6510288977)) (node (lf 3195173) (lf 7969714097152671875092) (lf 3195173) (lf 3195173))) (node (node (lf 14832607373) (lf 981884784928833590) (lf 14832607373) (lf 14832607373)) (node (lf 13356277955) (lf 8486466144289054965814) (lf 13356277955) (lf 13356277955)) (node (lf 811051) (lf 1022418281489170468) (lf 811051) (lf 811051)) (node (lf 3375445) (lf 1153040262198132762) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 882808891795603488) (lf 286731)) (node (lf 855771900802187406) (lf 1144026466142371916) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8412634141899923931268) (lf 8265060181606887161914) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693645) (lf 124809335062566) (lf 7315693645) (lf 7315693645))) (node (node (lf 7379454317793767374980) (lf 98964972404780) (lf 1153022671488221232) (lf 7379454317793767374980)) (node (lf 7046897705) (lf 1008918473160097836) (lf 7046897705) (lf 7046897705)) (node (lf 121509793800333) (lf 1135024762163740750) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007269) (lf 138003474858054) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 1135009369605242938) (lf 1153030369411907652) (lf 1812111379)) (node (lf 11363716797751741415444) (lf 963882476215304238) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 53332287332425) (lf 16845865059) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 1153006176531857422) (lf 3547567) (lf 3547567))) (node (node (lf 14564139161) (lf 1135033558861054054) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648923) (lf 8043744285419708792884) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859683) (lf 1022425977131155478) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 7969849205141493235732) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3539307) (lf 1153040262600785952) (lf 1597579)) (node (lf 2886000675) (lf 1008923974879150166) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575462789254) (lf 8486466146488078221370) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8523735087) (lf 140749300523056) (lf 8523735087) (lf 8523735087))) (node (node (lf 7453250302387237781643) (lf 98964972404782) (lf 990906279042613296) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 981902372551442476) (lf 12550758539) (lf 12550758539)) (node (lf 12396576851988690042896) (lf 1144052852273938510) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17181868216) (lf 16846127208) (lf 17181868216) (lf 17181868216))) (node (node (lf 46732801155093) (lf 119855827861582) (lf 140752254009424) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 126450682986542) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733439179) (lf 1022421578413490188) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260687) (lf 120958896685070) (lf 3260687) (lf 3260687))) (node (node (lf 14698111115) (lf 125354929586220) (lf 14698111115) (lf 14698111115)) (node (lf 8523341883) (lf 837769591484006454) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260036) (lf 124809334964250) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3506491) (lf 1153018271696814102) (lf 3506491) (lf 3506491)))) (node (node (node (lf 319495) (lf 3473789) (lf 828752498369429540) (lf 319495)) (node (lf 99517145063587) (lf 1144039660281905252) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027399365) (lf 1144026463994495052) (lf 14027399365) (lf 14027399365)) (node (lf 140753461969072) (lf 107764756799556) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 9961593105863934074886) (lf 139646903238702) (lf 140749837238328) (lf 9961593105863934074886)) (node (lf 91277957943850287122169870) (lf 1144040757645852716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569923) (lf 1135033558256894036) (lf 14698569923) (lf 14698569923)) (node (lf 208915598884972) (lf 6493974566855176880140) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 100615985504407) (lf 139646903238740) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 1035953265466703918) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510305367) (lf 1022431474152505358) (lf 6510305367) (lf 6510305367)) (node (lf 3195163) (lf 7969669061156398088212) (lf 3195163) (lf 3195163))) (node (node (lf 12684845197) (lf 837768497341087796) (lf 12684845197) (lf 12684845197)) (node (lf 139650796011678) (lf 981884780365332534) (lf 139650796011678) (lf 139650796011678)) (node (lf 57731273498665) (lf 1022431475360464928) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211591) (lf 990882088310046746) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605869320014184452) (lf 112160789856263) (lf 846773498109362214) (lf 79791760605869320014184452)) (node (lf 127005875298467) (lf 1135006070465789996) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 9371927886321861476428) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 17181409403) (lf 2007219) (lf 2007219))) (node (node (lf 3288604689) (lf 1144013269854748679) (lf 120960776110168) (lf 3288604689)) (node (lf 12282405043) (lf 1008906378532012078) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 9298167939321234718810) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249067261) (lf 855787292689154060) (lf 17249067261) (lf 17249067261))) (node (node (lf 5972893719) (lf 1144034161180262490) (lf 5972893719) (lf 5972893719)) (node (lf 12416639157) (lf 918833285667848244) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401054597152) (lf 1130517865612050452) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162407) (lf 7231862348601457147924) (lf 3162407) (lf 3162407))) (node (node (lf 990895282853200012) (lf 918836589168787514) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 14161600707) (lf 8412697182392592056374) (lf 14161600707) (lf 14161600707)) (node (lf 1941731) (lf 1022425978070679588) (lf 1941731) (lf 1941731)) (node (lf 3178841) (lf 990882088712699936) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548899) (lf 3424615) (lf 120958896832544) (lf 548899)) (node (lf 6509830169) (lf 123155906297934) (lf 6509830169) (lf 6509830169)) (node (lf 47834058006599) (lf 963872580610670650) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315497005) (lf 103365904982064) (lf 7315497005) (lf 7315497005))) (node (node (lf 2885787659) (lf 117656804573228) (lf 936852088397889584) (lf 2885787659)) (node (lf 11879653541) (lf 117653516173356) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132620) (lf 1035947767908483150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443547829) (lf 1130522267685158992) (lf 16443547829) (lf 16443547829))) (node (node (lf 10134659219) (lf 963882479369502796) (lf 120959433244740) (lf 10134659219)) (node (lf 103915996995749) (lf 1144026463994478638) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691792317210438467608) (lf 1022398488668962828) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227913) (lf 1153009475066789902) (lf 3227913) (lf 3227913))) (node (node (lf 50031738707979) (lf 1144040758250029158) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029082) (lf 9371909858729212428340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 811043) (lf 124809334931478) (lf 811043) (lf 811043)) (node (lf 3506485) (lf 990910675210141716) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 7010510435711887654948) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 1144031963700510806) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 8486484160886587736122) (lf 5436416071) (lf 5436416071)) (node (lf 17114718439) (lf 1022421581366280248) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217707533) (lf 102263507337262) (lf 1153040263674527792) (lf 42334217707533)) (node (lf 59926403915789) (lf 1135024762163740716) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206733) (lf 1144031961552699476) (lf 15101206733) (lf 15101206733)) (node (lf 1024123) (lf 5903597691702104670220) (lf 1024123) (lf 1024123))) (node (node (lf 10182981059645284720644) (lf 139646433083397) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638441930775) (lf 1008923970718318638) (lf 34638441930775) (lf 34638441930775)) (node (lf 1126020867820241050) (lf 1130517865075179532) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3195157) (lf 990896381156114446) (lf 3195157) (lf 3195157))) (node (node (lf 102815008776331) (lf 98966650126382) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638576148527) (lf 8264979114614571089974) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074083391570215076) (lf 1022407286104293408) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 936852086653059094) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1368199) (lf 3383707) (lf 972880884611612708) (lf 1368199)) (node (lf 1026913085091496068) (lf 100059182383148) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663051) (lf 1026932871938080844) (lf 1663051) (lf 1663051)) (node (lf 958547) (lf 114361826566224) (lf 958547) (lf 958547))) (node (node (lf 711647915559436422) (lf 98964972666932) (lf 972881985733853246) (lf 711647915559436422)) (node (lf 3288719405) (lf 98961684070446) (lf 3288719405) (lf 3288719405)) (node (lf 46734814781461) (lf 9298140915524447191126) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445872513900345131228) (lf 1153009474932572172) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118208171532435) (lf 1008923973201428566) (lf 118208171532435) (lf 118208171532435)) (node (lf 855785096552530070) (lf 1144052852273938478) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8523620439) (lf 140752723230734) (lf 8523620439) (lf 8523620439)) (node (lf 3178785) (lf 6125012668180596998164) (lf 3178785) (lf 3178785))) (node (node (lf 12684894357) (lf 981883685417205812) (lf 12684894357) (lf 12684894357)) (node (lf 3825606689) (lf 1144014369366589494) (lf 3825606689) (lf 3825606689)) (node (lf 1621353597059530792) (lf 124809335013408) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3342663) (lf 855787293628678170) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384583) (lf 119857371717722) (lf 828753597881057318) (lf 1384583)) (node (lf 1035927981128999046) (lf 963870381587218476) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535388872717) (lf 9371972922318135263308) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 1130517868430622782) (lf 1859795) (lf 1859795))) (node (node (lf 10805715087) (lf 1008906381149601846) (lf 17181409384) (lf 10805715087)) (node (lf 12550856883) (lf 918836583665713198) (lf 12550856883) (lf 12550856883)) (node (lf 65426780905495) (lf 9371972930014716657754) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105597) (lf 990896381021896716) (lf 2105597) (lf 2105597))) (node (node (lf 3825475609) (lf 1135030260460388448) (lf 3825475609) (lf 3825475609)) (node (lf 12416622745) (lf 8412634130898297126964) (lf 12416622745) (lf 12416622745)) (node (lf 141302345474257) (lf 124804502716436) (lf 141302345474257) (lf 141302345474257)) (node (lf 3309863) (lf 846773496901402644) (lf 3309863) (lf 3309863))) (node (node (lf 88521357615247) (lf 981886983952089146) (lf 88521357615247) (lf 88521357615247)) (node (lf 55531042021443) (lf 8412724203990356328502) (lf 55531042021443) (lf 55531042021443)) (node (lf 1958115) (lf 124805576458276) (lf 1958115) (lf 1958115)) (node (lf 3342681) (lf 747685506053357600) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 7969849211738563002400) (lf 1335429)) (node (lf 10805829777) (lf 139648580960334) (lf 10805829777) (lf 10805829777)) (node (lf 98531217821732469624815622) (lf 1135009369000886330) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484325) (lf 1022424879364341808) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403029131) (lf 125353386082348) (lf 140750106263600) (lf 10403029131)) (node (lf 1400875) (lf 138546787237932) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 1035951066443415630) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986798679) (lf 138002668781648) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 1144026463994478597) (lf 936857581124190278) (lf 10403111059)) (node (lf 101716973625493) (lf 123151745400878) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 1130491476795719692) (lf 14564384969) (lf 14564384969)) (node (lf 3178765) (lf 7305658328797149446158) (lf 3178765) (lf 3178765))) (node (node (lf 1270064576834265098) (lf 10603577388) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 12685107381) (lf 9371927873127721943092) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 1022408385213284378) (lf 1859747) (lf 1859747)) (node (lf 3473719) (lf 846761402407534614) (lf 3473719) (lf 3473719)))) (node (node (node (lf 303109) (lf 3252619) (lf 6789194542823244169252) (lf 303109)) (node (lf 8338730055520019054755) (lf 1135026963469008986) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 9371954898024021098554) (lf 5973286981) (lf 5973286981)) (node (lf 17248919761) (lf 1130517868027969592) (lf 17248919761) (lf 17248919761))) (node (node (lf 13758472331) (lf 8926167086) (lf 103366441893944) (lf 13758472331)) (node (lf 26941189349391) (lf 1135026961187029036) (lf 26941189349391) (lf 26941189349391)) (node (lf 1008921229187940496) (lf 1135026961187029076) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2072827) (lf 1152999579327774732) (lf 2072827) (lf 2072827))) (node (node (lf 810731505810817156) (lf 117656670355540) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65425170161703) (lf 1008926169741606958) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709890977997) (lf 124803965845516) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326229) (lf 990906276760911886) (lf 3326229) (lf 3326229))) (node (node (lf 8043618172539877081226) (lf 10603839534) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309471) (lf 918834385179476022) (lf 105015911309471) (lf 105015911309471)) (node (lf 108203214782563847118798886) (lf 1130504672277626912) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490115) (lf 990900779739562006) (lf 3490115) (lf 3490115)))) (node (node (node (lf 598023) (lf 3539327) (lf 882795693897973796) (lf 598023)) (node (lf 1368103) (lf 123151745138732) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 8043744298613848326220) (lf 6107553867) (lf 6107553867)) (node (lf 974899) (lf 124809066807384) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 1026919677798285319) (lf 120959433932868) (lf 1187857)) (node (lf 11879645328) (lf 1035926877187244078) (lf 11879645328) (lf 11879645328)) (node (lf 12544308436063486623812) (lf 9371954913417183887446) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9335178535360133824700) (lf 7305649320498383061004) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7895918115861830975622) (lf 1135024762902249558) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655861) (lf 8264961099116549947444) (lf 3825655861) (lf 3825655861)) (node (lf 8523571279) (lf 1022407285298987028) (lf 8523571279) (lf 8523571279)) (node (lf 3326241) (lf 6789122476433113088020) (lf 3326241) (lf 3326241))) (node (node (lf 14832607393) (lf 1144013272002838580) (lf 14832607393) (lf 14832607393)) (node (lf 175925618933792) (lf 1035927976699134006) (lf 175925618933792) (lf 175925618933792)) (node (lf 893003) (lf 140752723378208) (lf 893003) (lf 893003)) (node (lf 3178833) (lf 140750106083354) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1384581) (lf 125354929856612) (lf 103365233934374) (lf 1384581)) (node (lf 3288670247) (lf 981886979388424236) (lf 3288670247) (lf 3288670247)) (node (lf 12249124496039062568972) (lf 123151745450062) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007157) (lf 1022435875822960708) (lf 2007157) (lf 2007157))) (node (node (lf 11879456909) (lf 1144014369836744758) (lf 990900782423916606) (lf 11879456909)) (node (lf 12550824083) (lf 981886979388424238) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 9371972933313251541088) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 990910674673270796) (lf 3162371) (lf 3162371))) (node (node (lf 10805780631) (lf 1144037459715145824) (lf 10805780631) (lf 10805780631)) (node (lf 11585104751532957909018) (lf 1008905279020580916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709622460577) (lf 1022407285433204758) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440941) (lf 7305739396888977145876) (lf 3440941) (lf 3440941))) (node (node (lf 105014166282383) (lf 1135009371282964538) (lf 105014166282383) (lf 105014166282383)) (node (lf 55531042086981) (lf 8486529194683838267446) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859787) (lf 103365233893414) (lf 1859787) (lf 1859787)) (node (lf 3490139) (lf 990888685782564896) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p37068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc38a88450e42410c05c8ee31dbe16f476c504380f601fc16f804705ae411c82185bd2069446e12488a4a19f263c4a680490b9a0ff488d505192ea01c400f807f04e53b3607180e11d9925d682888fd1ee2431c31985c50cda01c40108081243e10a486791e912ea2662867c51b0d6a0d3c28150519ee2012493e90511305431e31985c6a0a30ccc34888e900fa011c024807f06be0de486790510b46431a7b8d21f1ee247a44cc5087a2d21ed281ec591008e012481e85bf0b46421a942c2a105994a0e28d86ac9ee301ec03f88a51ee2263c940c63324ff0b7c3244f718d32233435c86af06ba450a7b6c045008e3dcc7b885bd1ed949f62cc927c92eb25d42ac8932a4fb1a3c2d7527b80f601fc16f527990662042380c04b0e011c5e41f871700dd1d7e3f2821b0f661d7a93bc4b124434884037522980de48a412552758d0218342c8832d0482169c3659273901e210442652718302023a937c4fd042149b69208516a4d70dcc04752698fde1d064218740a4cf14940475233831648ca41bc84b106e199a38cc71900dd48fe10d923f0e894996930813324c71fc439bc8450e6d498621f8518a4bf01bc05c925da4261c5292dc10d02894956360925524b349642a785510aa6324292cd2591946156c66f52598aba157c64452558d861b0492a8cf124af324c2b08cd4a4ab1b0c3608c8724a733642aa8c9a990f155c2ac8c86a4a3060c0ae5197a32e1c82927c525249b12f4047524b87563012924c6990d423012923c2e505ce2d8a3cec8410f3949163448839908220e4333479190961e423f9c83f0fe5490e3ab872990861ca2920c7f3247f20fc3ad4bb9875e0ecc5dc523d854a46ba91dd1ff0f5948e62ad8caea42721143904cd799ae15749094cd799ae158464c523782b60d6291ac18d2467040c047523188a61ab2917c105011d487e334921f0d5d48b639088450e8548ae1fa84dea4531d9c38a47198e3204cc418873aa44f01bc2599221a4421c5a912c44302f215b428c84b324471fcc910c83f0fc1487e2fc86490c8e041c90ec29b05bd1da641f8768a437261c4c5808ea43303ec0475217a2820f6290ac18f011d484e2af8c8ea4230a941c0520f89920fbc214520d850a092a905c2ff05fa4722400c7b10f7a2002904c103044d481e2869132a40b063c14d9203820e023a900c7bd0f6147fe4198818a36717ac8d987aca35f1af41dc91aea3fb0b5c16751fb90aa1e9c8fcc6b90dc6197c1be51f7a2d2211a8fac6bd075646ba8dac593236947ce2ff86770a7547c616b83dca3df1b1489c839b22760bf417f91cc8e9b210c3a651ed8eba46868d0806ea2731b1430382ad055e44e23d1c8050f451c46388877aa3d71874323482b905617aa8f4c6350dc9472e362867b05fa0bfc8e5853c90931b1429b867b07391c2e3858848a3cf0bdc8dc51e58d021b428f0c1a523c11fe642b87f8a3c71adc30a82d70d9e0f74404c84910961eda386c70d1011059608f8164a3631b1417b91b0a3c31b1417b83bf072d477e36283c30dd5477636281bb2389476e0ad835aa3b318bc35c869d077a1b8a364c6b90d9246dc8ebc6b90d32189c37145c18b2617028eac6130da71a0c36951d3852216c2413c711104e17aa414c5eb059a20a44258786a3a317ac4238857104d473e2cd859f04e51ffe38687fea37f1b148df47fb90961fea8e6c46b239711a401b51c988ce118c01b51c78b3a167c01b51c5899214f28e1c84f0fb720cc3ed51c1836606dc01b47018e021ca406551bf87461b7a8dec6b90dc546ee2cc86930c3e16c28dcc15b06ad46de8d48854902f210440b51b5883217028d9c833105546c61df8394a35f0b9c1be51ad8992056c28451ab8ff246a642b88468f1720cc3c551a78f1620cc42e51a5822e04fa8d1c05704e146864188718a33f0f9c215519d808e0a4411a825886630d341bc4327864e19bc198519b80ae0a4c13851998e6e465e4228758833f132429b419d833e00340ce5195823a046c33e519385e20e528c8c2ef06ad463e2cd85c30c11463611a825704aa1a5c1954ff7846a095a7f8c69106553fae7f58ff704fa3fc27f5c28305123faa8c5c057052a023a8c4c4650c11461e1bc91858d220cba8c1c31b06f146060ea81db065d1d9e4228766a2fb0a448be517f8316089a8bec057046a09d28bdc057052609da8bcc011000a0004037841b0e261f3642187cc8da31c4442386d0a2ef1a0c35c869b098645d68ba86d1108e1c443d3883506fa179c33351758bba1784333837d22e720e442087aaa2e3020c293482d8fba17ac386882ca2df147c280516d836a06e401b516b89921b0c29e8469085545a642b87a6870b1ae4173869d070a454437151678956116423e5137a26e14f28b2d0d11dde11dc86a514d8b221a24308914ca2c70d7c1ed516182b6140a8afc2f1065d13962c8860f07fe139418385a8a2bb16642d7515b84820b4c15c47bb90be0f74387c70f0f75456622886aca2af1b3c2f0837ca2ab102401b51538d0a1854365514b86fe19648a5515190b21ea642587a8a29f0b941be514d849216a28a5c3810bc21b2a8a4c6b90c5e0a8437191478bd621644258828a28b0f9c224868f0821450e16b862f076a0f6437191418f6a44fe42b8854a27b1854367513b8a7619ec1cd51398a7644de26784d1006d) (ReplayFast.packedGroup 6 0x10c2215c059085510a602c8428885f016421746e98d821ba2372c6c10dc91bae36086ea84ef015c13b4257808e095a29cc6c30a7114de3618536873b1b141ce453d8d8614f229ac6c30a6914ee361853a8db71afc36d423f8b3e08fa1f9c59d07e5036602980d881bb014c06e45cb8b36172a0afc05502bd058602a816082c701540b140db80a6036a06bc05301ad030e02180c2827f011409f415d80aa05722d8c5990b6116d62cc85b48b93166c2e445c78b36171a2e2c59b0b890956023825484bb011c12e4259808e096212dc04704b5103e024840e881b012420644138092104a208c049082110560248414872b1b141ca43978d8a0e5a1ccc6c507310e6e362839aa2a71adc8a945b38b3216ca2dbc5990b6d1b7e35f86de8dbb1afc36e46d98d7e1b6236bc6bf0dad4a2635b9288a0a3011c82852ab8c3249f28f9c6c323e5473e02b91cea28b01248a246ff8dfe006206ac0d5014e4aa60548608a54f01bc09887370e294a96216859d07de19f2951c67d02524a6a950c601055e0ab433e929f8996133401b529da03643b42b690f2a537180494d4f7182ea01047b8529b8bfe02bc8e35299a0de422c19d8faca52f406c86083d7213d4a560f981ed013e030a1f6c3ed08554a4e33586aca5231a3c2cc85b10d5e0a648b9528f8d1e1ab2946c61104920ae28edc2f7077e476a945ca470aa628fa944c6bb0d7233ea93fd27f250f016428352858d321a6c67250c786e6431a8acd1590ab2155c64751599942158466e45af8d1e45642d75281a4ce48ea812d0250b463fba93fc5070a060fbc21552678ab249762a98c98a47732842af8ceea3f7148c93351e58306060435851738d5a1abc8a7c18f06f1431e1b8808ea1070dc4357505180ee009c12c4f1980aa015c1ad47b18f621ef478c46d18d6e1b42827c681054e40f61dd862f0f4f1adc82747118e221e9a81bc66d09f61ac27f9c78f06120d74357487f8d021834365c6b70d9521562cd90c690331e543c0c8330f011b8e1d991728b7f41647c683072181031e06385f700f601fc93f42719ace37ac1838e34818f031c024927d243e21fc2df88190dc201c400f807f208a3fcc43182710792431c84290370c5e1adc47c869d04c61b8c4c088550c1a47927f9d0450d6e237445788d50c1a1a04317905090d70e7c7f948198b7e012493e8071003e01fc4358271218e20641d983b511652066038807f003e09c440c9037918a1b9c46548198d6e0114023881911ca23ec34882f10d3a0cb41ae914311453fce02280470d22457a40cd1d710ba20cc40c86990c5e23e4131903d21020e7c46e48f991f21a048fd486b80f601fc431886b25022392435c5bf10c622bc1da804924fa2374373c681229d16fe373807100fe007c7f98271218e012493e91e900e201fc00f8271008e012447f88cf130e264c1e489110762164431586a104c6420c81b82a70b4647d491d85be8dcf4a143738045008e49741e1886aa50b011402388ed24bb1a447884ff390c623b437383c510d521fe063804924fa01c400f807f10fe09c4863925d1fe545068a083daa4bb01f4181807f06f24972932c74d03314976038807f003e09c4342925d118a22cc465860d07661b2292ec6850d6e0ed48fd869d06be450c83c8263114547ee47c88fb229f183436450cf854e47d2366c6b70d99419e153914e9fe7012493e921f23d2433c4c3487f9fe621fc0638685009249f403d807f05be446c83388c5113a26041da91738c2a1b22833c60d22e60924023905903be41aa7f9d21f23d2012493e89870606031c03d804700fe487c2c8860d1fe60b7c1d3911b23f53fce03d804700fe417c46782df20cd21fe0638685009249f403d807f243e3fcc462887f130e0ed416f889d223618543648980a353097c16982cc90ff1b9c1e2887e9fe7031c342830300f601fc90f860d05be446c8d483a71fe618342c8804723f747ec1249058a3f7007c00d82b10d6e22a4448888b114618d415382e5075a18ac304837d08ae46ca8d4c07b00fe0b7c306868520be433c7f9d1730492011c7f9904905ae0f5436488caa2e71a1444588a3076a1b2288dc6330c91433e03d807f05be011c467906791520b5c1249048a0bf0f043735051854e413e36591a923f5410e82190daa08b0ed41d788b6a087168c86846d18da21e9a7b9c8530e1e0f627b8c4db24c93db647488638d22218a78cc85f23ad3c46178839f065d3b8e1848811902220cc3ca4edf854a47d276cc80f10821dfa766c2d725093ae6171835f068119362fe864c92eb0b5c452494d8f161eb2499d1730ccd218e022804705de218a3c2c8570f09218e1b7832c818f031c0238edf1bf11c8613e8e1086cb497403740c7809249f44c18f710d22031c43188cd00f6011c03f88a505be0b5c82081df2089031e1b28721119a25340638932929b233476f8ed911490d964ba898f1ee21a44474894d009249f44c18045008e173c1238f7320be136c83386a906ca413a390c72100f6006c0388edf01b23b3402180471d7203a47884ecd8086011c7664edf9ee21a44474804924fa446c4c14ed980f6006c038804700fe0b5c16f80d91e31218e88d88e88e431c8446646e78c6a1b9a390d051009249f44c18f7112ea433c34888e9129a446c4c78863008600e40388021008e02042158f6d025e)) (q (ReplayFast.packedGroup 6 0x8e412c53c78ae2149a9e2c131001a02e29e1c68f0b614f061a4867ca77f1da49dec72301714eee243840ca773043c09953b7814e03629dac74327671cdc09953b1801a02ea9d7c10d275b04cc39a93ab8e8220aa9d4c2690ec61d9239ec76d0e794e9e19d822b04d14e7e049939ea74b484c39553a382624d540a240cd812603329cfc0cb273e1caa9d0c113033605143a28750a73f484c05d539d812a02e40cd939b8e9a1c7a9ccc09d01ea035a8fcd13f22d247e29cbc7b70f6a1ea489f91f8a72b19e41ac53938cb6198c9c8d1bd271f45441be538d852e09629c5c29904ad4e26171835f06114e1e081917ea70b05ac9b8811327071cb43a281449a8303c40738d40a703110c2b680f124ed4dfe04e80c2a6fb1324281537ba1ce15ac80a53798bb646f29bbc933105d4d4e9a983d8a6eb0d2c42a53738226050a9b8c09b01954296221843d21493dbe01e8041007e3dba9b2c29b26c94dbe7458e0d0b7a3aa29b6c0ff24394dae3b68714a6d31c543df85d8a6cf08ac125536581f20b7a9b1c049008612529b0c29b26bf021c16f533d8d8a4cf29aed1b70d9d4d6e26184e0a6b305fc0b1535782624d5639b8742a6a71df43db535185c64c529a7c80922c54d3614491a0a6971a0c96053298c1e4ca29a4c45b08fd4d1e34686aca68b184c3675343823e057a9a0c35f05c60d0a99fc36f26714cf617b867ca6631a44998533b84921a242d3533985de3fc299bc7ff10a24cd634186cca6671a34358533186de1ac2997c5e10d954cb6177836f06514cae1248308a6530ffc2d45327879e4c8a992c39f23254c8e1cf9312a6434a841cd531f8d2e457298ec68f23a54c6e1ce81d307294c660be815ca62f098c16653158b261a8441c531385e20e5a988c631226d0e661578398a61f1a14366530d8e3a211a985c7170e594c260c18162a60f1e643335305852a09da981c2d707b14c06178832aa5ff04ac0f452fd82fe057297dc7370e254be62ef86caa5ef06c48f752f583624bc2979c4c309bd4bc623285430a754886178867c895f488425752ef8e161b2a976c6810d954bae33e92e387d6103231bc6370dc9474e2e285c90bda474c97191a2a5d346dc36552e784720952972c7ed10a14b8e11a85b0a5c30f9c21452dfa3ee0dfa96ec60f0a1a1a1c26187eb87fe137c23d87db0fd54b6e2a486d6a5b3061c1bc52d78a92161296ac6ad25a71a441bc52d18c3e1a4c36b52b38c3e4aca967c18102b94b36346918ca5970e7c1cd52c985360de2963c7150eee0992962c2830e2d3f2e172837e9f933f242778fcaa58709247f940dd814a037289ec60f22794b0630a86caa57f151c2c652bd87fe446295dc3ff0a1a130c34384dea5731c0c39552b7828e4ad63a08708a5671a4c8ae52b1814a035a957c5f30dad49d62d2925b89be493e3f68812a467151436b52258c261b2a908d1ab0d95036e07d80daa41b152c31186dca31b188c2a586d6a307213c3655175852e09728b5c68d0d5d455e019815ca297047c0ae51438c261b22266c5070a0213340ae513d87fe169289dc0f901b544de1508804a0cf1bfc3844ff38d123fca82fc6b724e9215e35b917490971adc8ab44e58d12139206ac05301a9211625d924e90871b0c89b4841808e463241fc6b7229520f635c91428b5f16642d7483b81e2489241ac05922d520ce362913a870b0ee41c248318d82417a417c6bd20cd20ae026925a904b0a6c91948238d7a4842410c03f2419207e35b913c86630604198480f8532460a1c0c6bd070116962c885a4826300f4098424d807e0932125c03f0495100e02084028803010420044058082101205cc03b017102ee01d80ba817b00ec05e4147809a051a0a2c04d028905260268148828701340a14135807a04d2064c04b0191033602580cc8197012c06540d180960342067c04b019d099e027826684d3013c1344265809e099209bc03d026d101e020840684d7013c1354133807a04ca20ec0510839107e028841e8837014420d442380a2108a210c05108411df6425877c8e3b215c38e471b90ae1c6a383c8310e0d1f1e41887c68eeb20c43ba476b90621daa392c8310e49202e41888208e5f20c439747e390621f8a3e9c8310fa51c1641f87048fa320fc40f47c5907e1f123b9c83f0ee51d1641f87448e7320fc39c47bd907e1f423ccc7bd0f311e0e3de878287cb202c1f247ed90161fb23eec80b0fb92016419882a84672104119479390821e4a3f4c8410fd11f2e420880e8f671ecc3e547f78f6620923f2c7b30fed1f5e3d987e48f871ecc3eb47bf900a208a3c6c8050f191dde40287768edb20143b64703908a1c0a3b7c8450f851d3e422874e8dff210c37f476390861dba333c83d0ccd1d8641d86668e3b20d433345eb905e17aa1f2c7bf07c908ce3b182328e371d84119406f8e3a01ba38ac71b00dd1c4e38a806e8e131c4c03740198e120062383c70700311c1638280188e071c0c00c437d8d7a0df21bfc6bd06fd0e0e35e83828d9f1adc367452d8d7614b22d3c5910b4d16a62c885a887db01641f6525180aa4942907c059241d47a636091e8a55b0a448d151d38b32474a8d2c0452349467e02c919e82cb01540b251c58d8647120cfc6c3033d464e36291929fef0a447fb427380ae09ca13ac05704e909e602b8278885b0164216443180b2) (q (ReplayFast.packedGroup 6 0x30c017840c8e3300f438c551787c616f420e5515840a4ac2a89c1832685544602180fd011d543e3a98725017554361d6882ea42f1a741d9835f242e46f2a85c3eb0825542627781448907040424180a30185541e08783070261490610d92410a255416027843b0b7a1c543bb8268aa0700d412c5501807e05bc0268447269953fe0b58113247e050aa7ec13324c6144aa7dc11f24a153e601780d8a2e3021c8b854f784fa08ac12654f5853216c29d7c169275d53ce30e8498a9e3086c8cc8132a5c3112497054ef805a0362a76c041087e4682a75c44f277553a604d80c8a9cf38641eb8e34a9cb15a475454e3814a471aa70cdad0ada36a2a6fc36f2951536e02a805727295366a6c94daa9bb2ff41d58c3ea9b728041d589eca9b30ebc1d989e0976f0ebc1d98bb6a9af015408f91c703460572a6ac0e31a9d534e6ad81751ba553463e6841ca99f05a4a66c10d028553162d18deaa9835304741843d1d391c86a6287211bed532e0bc81711ae1532607494c7812a02e29c6c5990b3e4e32a62c2890506378aa61c041007e37b2a60c445088239f2914c22b245152fea5f87129a6b03a40788d34a78b1c5c38987230e6e4f12a5fc737026d52f639680caa97700f40208d6aa9730c7ca5454b7813a0362a5ad4b51c5209fc70854b5851a0a0c6fd54b3a966374c2b38dcea96715ac2b48e94a96335c42b68d6ca95f1d1c0a254ad821e3dc2a55c14524d2144a8cbd197043552a62cc859f24ad529e8b4878ea94b168c6e454a382d60512a50c051009a363aa4fc6770b3616742158504a93b375c74c856d1d4949d630783ff24e9526e6e484db1ba552662cc859d08215256a4a8db8a92f1efc38a54958b7a372aa49c487089e103aa48cdf71aee0c1c722548f83f60d5aa46ce4507ae38a2a44cde70b4638e2a41cdd71c820f5c7135481820212faa38c6790b36167c044818f04e60d62918c66b246106e62b08a16836b06e40da91c6a4af0a6412c4f438d12168c1844f398dc2496492b4e479b7a36dc1838d5a9c5b377c72383d71c593566149827291bf1bbc8f441ab835e06ac01b405f809a017c78648d98fa61fd2430c18309fa058202fcd590d22013c790805f069e3c9c6ac80511e7a469478491450d1e3ce48ce88df1e8d017e6ac80511e7a017c8a28f3880bf5224784948300a23cf4a3884fd1e86139c0278f2109b6218402f88d9291a52042d0919d1e36168c7a3548d80aa15a42b38f171e8205fc082808f23160a4479383071e35017e26d84e70016001c02d805f060604d439d873f0f8e1f94200851308de15942b485671e2e3d04a45c105097d52266ac94878d224692a42c3e70821520e0288f3d28e213f47a184e71ab2013c7908425089611248be8f471e823ce478d85670b46520426d8f091e8a46940ec86970b1625c2a40c00b00b6017c28984050f8e1fd2a38cd59009e3c847a394811e86520c045808d02c200c408b947104e9520ea408f431e8e520ca3d8160a90735640288f3d0066045c21694719e12014479e804f1e42170c34891450d1e51c479c8f1b09b6168c4a4548180a23cf40278f211e8e35640c18161022e1a448a286a90d1e3c2479c8f27233a237e78d83070b46237a6acc04f1e42014479e8d591aae1ab40c184fd28320d3c357547f89fe19f2a3ec7590e6e04c2a3dc1810d6951e614a8274a34b05f48d25477846a0952a3ac2c920dd51ce14985c895bb1a143408adca8e346742e3546f85fa0ab41ca546d8d4e19f28f7c1b10a8647baa35c0f72561190e321863d0c1151a64df85591389519e02a8053042551960dd91cb28bd518ea2e839aa8c3119429f8538a8bf06eca2e839ca39719ec8e5545d8c0e0ab41578842a86b0ffca1a545b88ca14d2a2cc29904b9515e0188258a883215488d943b05265102328c72f0ea5193e32885ed0c9d515630e84b70c8d514e0bf815ea8a30b8c351871ca89f00c48d151cb8a7a11ac8e5544d89921402a25d1dd0376181c1ce5449a402217c8de544784e60d52a22c3b32379510e14b82dea883041c16f543fa37a17941be543d85ee0e52a1dc6330c8d50e64028760a60f4e241719306a86f4b8c20683e70a011ff693c87fca86b169423d94338fba204aa18c3af054a4e42843d08707b150be177867ca85b0a941be542b846a468aa14c18d284f04141135425a27e46f2a11c2f502760caa8c8c36f232150860d8941f89924bc2a0ec2c904c9506e0c086a90b8e0d3ca0cc161282f048c090867ca82b106ca09c7c30e655046016940f81ee50360fd80d6a817060c27e815ea813136ca03c10d0269126e2f685fb0929124e24d85f309251d7e078875f0959501617982f906f1500e17e82ad0735500621a83e302664f9420053ff8b7a099a9fec75b04354fee2de826708421f0c3bc53f9807603b438453f7863e04fa9fac7c30e951e3638a82dd8f1a0b729e8c3b5075a0ec45dd4765a7a21d929f9c4010f661c9a9f8c45325ab023404592d4a7df02340448526a7db050c0098264a7d74f9409953e9834e14da9f3c5ed0bf6125a9f2c7b30e7d4f8e04d8700a7c342e49efc1df213d4f7621d8716a7b71a1436553d985de0d529ebc6950dbd1236241848d0c114f560ba810d09de051a9e9c487097d4f463b18266a6ff03d49bf53cf824a19f29e6c0fb01b14f2e0868132a793) (ReplayFast.packedGroup 6 0x23c22490932a8e55ca0a5c14d253242741fd90992afa3ddc7fc814b212e4eb4aaa9092a75b15b408594f10ada00f412c93ad089242549ee93fca75b426c2b6811f1fa200ccaa8957708de3b9404a9197a32e02ea0a5d299023e07a47bb9299029a42741fd9099088e55f412c810b0056009400e81012b0a424c26d871900a2012c84a8f230896023c0a580d6829b4a641fd90991eee00cc0a684db2126426c9d68ff901e203a484b8ee5089e55da9d6c17f2abe07749d6414d829a425484e83fb2132111cabe8f77021613a428a526189d242528a7d40d1e45053606f929907f642647bb802b00664f54930814d02ae5494225909701ae453a9eac4db2126426c224954f2aee121c9d6d5671dc94986abe8f77021604cc06f9299213a0fec84c84472afa009400e80330e7e1f9493090930892023c0bf8ff92aca1462930c3fb21323ddc01992611ff25554ab152618e7e1f9494c80df07f64264abe817f2a4a112c84b856724c14a661fd90992afa3ddc0858fad2532424c26d84ed27594a667d6909d07f64264abe8f7702164f5494c8ff9275a111cac593d5009a5632ac5d3d5009a00f412c844f212e03c4ac5558da136111c01e825900665544abb84871dca425c074958b8ada56268d087f50a2d4f5601984e709de42542248428a53355cc94c8fad213a0fec84c957d1eee42542248447007a096408580330a2a554420885a127aa425ca27c48721354f5602680ed26d14a667d6804d213a0fec84c84472afa3ddc12c810b00664a649ea87430e821cdc099909b03ba3b949fc9097089e121caa852999eee4274abe83fb21323eb40268447007a096401883332a224a64772944f1e46561484b849f01ce1084ac3c7c300dd5616019957b889e554e244840ca89f3eb4a27906f067a42440ff9398a89f0ccca27529980620ccc8d19298a7574eac384529986663eb4026909d07f64264223957d1eee00f412c810b253255ecaaf8379212e0c0c07692a6aa2316e42de9552a29f039c79143fba13a0fec84b84452a223fe48a79095089a55f47bb803d04b200ccac28428ab0703c4ac1558581e213f47d695838ad60134ab5d1a10ba31d7410d43fb80564f347bb95111ff2453c84a8033089a55f484e8025003a3c8c1fd808f0a4210a21fdd56b1f5a0404772809301c6012c019844d007a096408584290856139c2dc94a30e921d0c3a387bf2426468405d83fb0ba155ae2269569806655aa8a7d57d213a3ddc01e82592ad2425c229914f1f5a047c0c18fd12a4a037c07d93dd1e46557639684a726e1453e7bb9569212e114cabe810b004a0074018914f01be55740478143031e1d0c845873702620c0c18382552081453e7bb909d08760144abe803d04b2453aac0c0fb01ad55a670c8e1b2ad23eb4abfd09f2aeb1a94a0b556980a2427421d8f77007a55f412c95111ff203c48a7c7090e82042c0a1833300a2096484e843b2afa3ddc01e91a10e76042c098830306be453c8455511aafa42747bb8259004a00740c69569212e1114abf8fad009a560484a95752a22023c77280df01ee4fe47918729093e024c065557588a2424caba803d04b24f74391909b03ba071c7728fd1012a551aac0d57f1f5a013484e9569212e11140c6957d04b2009400e844d2a22023c77280df01ee4fe479187290126547aabfc18d004a0074abf9095089a13f404782250a4d55fe08f8fd1213a55a484b818d2afa3ddc01e8259004a0074019957f21261144a88808f1dca037c04a93dd0e4602ec237840caaff014408f8fd1088a00f412c95711dca025407683652a8d55f67bb816902ea05cc7d690992afa422aab4c4532ad155f670c8e1b2ab155ee0bf818b253155e627792e121294f3e25c840e87f711bc21985a107f6103c8494127824e4f3aabbc4db2aa2123c849557581da55ce772957183ba426aab7c0510e31555607881710216136caaa556da13255ae27e8428aad306340829524aacf03b484b555d86660504012801d0062037c047818f23464a62aadd3f5083d096612c955d2115145628a93b30fe1096612c827b00624274141955aa8fb51f410d55658ada558e84b9561889610a212cc25920820a2484e5557891e551477242599c36386417d95570cfa00c413d83210d1e0962aabc333023a3ddc03495571f5a042c0a187430e6e55841818130aac309ec0188254aaaf555caae908b069e41bc141909caabb0a3c84e555784f6557484581812aae0de2aafc025003a113c917555d84f600c4140955ba34641baaacc6a9282d555e70c8e1b0d22505aaaac56d29e1554e13a906eaaa3136c2069092aa9f0f9c224840caa9b122425f554b88a2149aaa4c1d92135551e07684770175551604a80baaa8710dc20d554182d648fc0a254cd831a03dc11353b582d24ed4a66553f869e54f614a8378aa77038423b953989464e7a9a1c1f5268554de228808eaa6b024c07080caaa6718643245531a82e057aa97c6f10dd154b62268428aa570804a89552989e6106aa93c117040e057a444c3450cf9221e4448887011d4f7602893dcaa4b0074012808e8047006c011808e86430c84189867ca917114ca45552388a621542155521891e1032191c13f062a0c8c33e53b982e24ee2051c0a101461822a8fc4a30195547616480c8a8ef0a44a3b551b893e032aa8cc085011a)))) (q (q (ReplayFast.packedGroup 6 0x4254931955902723eb408b8f77007a047c7e88003011a09640858033289e4264aae90932aa60a44837804f0a2a4f54aa8871308de426c9099556aaa75574849944f2132034484a92632ab204e47d681171eee00f408f8fd10006023412c80332082554c9ea955108de426c2478ee52a8a1c8c39c87172a0e013c845829520dd554ea27909901a24254931955902723eb408b95531eed558e30c85b0aabb04e47d6944f2132045c7bb84db01a2425493195592aa7042c28a544f81a2425409c8fad00060234ab4526382723eb4001808d00664274223956c81a3034421d909c81a304e47d681171eee000c068906f052a422c1489041060e556408f8fd1011a096401995070e6a1cec3e6876b24c6106c00b83e3289e0932931c0510006021401584a724c503460288003010a00ac06892639e46498c06b544fa12616842085263aab204e47d681171eee00f40018089011a09640ab81fb1ff2554c93191a10eba086c2b285690a4e4262931cff92ab204e47d681171eee047c7e880030112023407890972aba149c84c944f0ad2144c93193b8aabb3fe407890970aee427aaa9c1391f5a047c08b81ec81a304e47d6811f1fa2026cab1955d01c63fe40fe9091094e0b24aa980d1002e5052aaec1391f5a047c7e880512ab2045c7bb803d04b21c5caae5563894e04e47d680512ab2045c7bb803d0006022404282590216554c00b841b0f9e1f3439b870901c6039c7fc90970266513c84c857f044d554eaa984210b7a4272aafc4890185554e09c8fad023e3f4404d80512ab2045c7bb803d0006023412c810b00661f3c3e687030e120f8c07380e12126425caa98ee4aab304e47d681171eee386470d817502e64264aac908aaa93525c2ea4139800600cc046813909ce10a409c84f32129548e0499562829b0384772413982723fe40a695491eed0536a91909902de0534085944f02661cd43a0955ea89f000c046803309b65544a279092aabf548c84c816f02160512a91d55f211605b409c8ff9029a15fc0a0800301120214046810b0056009400e80310066089c0d085271fa24a7c0a287430e6e426c0ec8f772a0e410428482912a45558e07080baaabf04e47fc814d028200ac018801d004a15fc001808d0112149c94f82950066548c284414da12e05340b4816d02de3ddc84590991c3638648a755378c4216c20a6c14d1eee04e4aa48ff8a7770f8caa153ab893a550a0a6c03d009a09649dd814d2abe46820a6c0ed1dca04e4ab88ff88273013412c816b02723f4408c8f77007a053484b80f12abe4eaa9ddc7471055053609c8fd102323ddc0b5804d0216528c3a187470e6e04cc0a6803d00060214046825909b6426484d8571097e122c772909d01d211048d0413982724eec791414d829a424a9ddc003010a4eb601580d887f708ac132414da136000c04680332775052e020843d234104e608593848007096408580330296045c7d6804d07f63fe40b58003212e053479180e302724264a9b81011dca00ec9d6909509e6528c3a391a1086a424ca75909aa75b0fec7fc814b02323f44ab1814d1e46045c7d6810b00664a649c2c09b01c605ac9c293a10aa2550209cd56307f63fe40a68f2301c6000c84b814b022e3eb40b5804d04b2042c0198139212a426ca75909329da1d1c9d6413987f63fe40a68f2301c6000c84b814b022e3eb40b5804d04b2042ca8484390e8e4684a76803b21263b940808138aac70fec7fc814d1e46038c00190970296045c7d6816b009a0964085844b08a6113c84a909921265424a768746829b000c84b814b01f6053477281e3213505360a58003212e54dc84c81392126045c7d683fb1ff205ac0268259021600cc074814d043653b43a381452a12139cab29094aa6f009400e818908a6023a0a6c139212601040a581171f5a0fec7fc816b009a09643ad875d0e2e53b421990990312549209cc003212e052c22781392a49000e1fd8ff90296045c7d68259021603c4aaf95111dca558c0209093000603d40a690990ada55042739578829b009400e81892a6d000eab18003213a052caaf83fb1ff203c408b8fad02d604647e8810b00623c8cab390952a36127c39687bd0e8a10740a68142aacf558c02090930066112420695630082424c12c814b022e3eb41fd8ff92abe5444772848f2135558e019814b2abe0fec7fc80f1022e3eb40b5804d04b2042c38491a10e821d740a284e72ac64254214844d2ace4262ab7c44d011d559e2b6821aaac7052c08b8fad02160fec7fc816b0e8213cc0a2551b8136546aaafc4452139544601d816b2b054eb60a2929989ce10a28a7c6a923290feeaa4814a829b0ccca88414b84b2042c012801d1eee4274abe83fb2132111c94c814d029605fc8a79097020a557c04790930896136cab79094a29f4a640a5817f07f642647bb93ad09b6424c8a7805100964254791844901ee54928a7cf772532047c7e8814b07f642649d6814d213a111cabe803d04b200cc3899213229e021c07e95511dca55562379544a29f3ddc0159299023e3f440a583fb21324eb426d9093213655f484e844704b2053401e87090e5205fc012801d011e07742248ee5212a0254a8d914ea75b4a640a5817f029a42741fd9099088e55f47bb82590216009400e87190266014402580050e764254791872501ee) (ReplayFast.packedGroup 6 0x5a2e17b83bf2ba206dc78c81b3238d5a2602c929f28fe04a2b43c1a5264547b610d804f23d95a1654982d7162d5a0e077828d2ad55a06169864aacff0bd4b3ec5ff0cf9594617386832ca159ee1df9464acf306ecacd56778d220bc495092ca85eb0bcc17a5675825607aab39d5710cf959c634882ef06de4644196813d2b9959be2f3866306f959462619650acdb0eb44e6566b8dfe1c7ab34c51b26f9599e348836f0d6559962d18402acc7149428d8160acc32f241d88b16acbf2fd41d88b44acbb19b435952cb85e24b2ab2dc3ff2aa548ae285922aa7c706ecae847df81ce12b49f187deacb3013c02582d0ac6b0ffcb1a56578cde1acab2ad1f72581594e3188804aca31a8c42b564f86be0c2a2e5c05700b2172ab26c2652c971dd43a35649848208fab23c08d04e558462629610ac8b08d41ac5643846a09cab20c39f2b7158fe2a081b1033d58f60659243a486086a8cbc09501d2465ab1dd357028558e60878130a8fb043c0b8947ca333466410d5637807a010427156198b2658623cbc7ed0f2d493e92785a8ac6b138c9a4812b2c6702c40f449338d7a0b9c76f86a312654cb6348932cac6304ac270562f875a0a9c1c0562d83de0c940f5562ba8664d22b14c5930c522012400c8010701589e264867cac4b18a441342fb85f600dab11c52d0bd20e02b10c41109254f5e31193d6ac3f0ea41ec561d8f020aeab0dc1a728c1421e843942cac331a7c41c56178f5a45a43c587b5059a0f6412f835d06a9585608c813eac271144206561188be14b2b07c7b707b106fe01981bea1934c7c2d94eeda19211dc77651898c3a4622b06c08901060b7ab05c0ff0185582630b8804ac0f047c068560584be3ae2b01d45d23960e6a859c697216558061ce85fd0dd557fe52889eb04c6272aafec5930d42098cac947fd8d0e0ffc3fe95fb898a116c29655f98e3a20323fec7fd0b5157de1f78428abeb17b42fd849087d30fa420955f388a21042af8c1f301fe4a52859c62122ba42cc2d855ef84a200daaf6c3e9081957ae1e78396abd316c42da844907ce188420647918f221edaaa4c4452a91579e0c4813eabcb01642138036abc70a5413955e18bf614f2aefc18302bd5776262852cabb701540298210abb30fc426948499092181c29c55d799f2339c2ad8cacabab1aec2628836aba70694ae85155a8ba472c1ce50b384a245527bcd0b31ef2136c85355d185ee0efc1ce479f86820b343c5879ea35318cc32591a910a9573e0c0815e97632ec41d783ab17c52ec661583b31761518e0dd9462ab9b045c0af55cb8d3a44fc8b491bd0bca47d22d3c60d0d02169a8e6c4650a710bd633d82f5239a14f2ae4c5412b8f57040d595c58a6e14e426895c388d600daae0c4cf08d214d2adfc2d705424a32adec2a710fe47dc8fa55bb8d96211c8b483af0d3a47d42f292e8ab3b211c2f2959cab73150497b55b783620bdc1cd55b5834e14f2ad9c78310a556c635a95af8afe193a974d2e92379493625d924cab5b4f6c8fb882ea85b0b94a1653218d8a4c828a3c6b9228d14560ba8514aa0b0a0ca824323830e0c8aa78c17129e14fee21d93faa837166ca0d538182f24e02950c6c525414a9602c92a4a35f1a748d7557f888e55faa9cc0e92a714bce34192f2a70b044c9c2554182265502ad5c16b04354e4e2f1939290830a44420558f8872563a014c44f005148be02a922eaa0f05cca83551b81ce546aa8fc0e72a3d545e2209516aa1305bca8455a982e204ca9cfc0e1273d50260b79408a7ff0a0c9ff42338b2e08ca38dc5970e350f962ca83e4a7af0e949eb552782fa549aa90c4512a41522e2bf948aa6cf09f49b35471830651c2ad3c18727ed4f661b793d8819b038406655a5852e095a415c16910554ede07c93b680bf012c02f548588925212a5bc0f5296d5126228949887db112c1f6521f8be2487a956c2352559467e224919e9fef011c7fb51af877251248d751478b26451c8eb557185ea55c2a7ec17529f9568e1d690872a19568690088530d99567e10f821d011d56768b4837cab3711942a18538ab33553c2e24cc3954e185466386f7154e18446618615198e185c62a854b25a1565e2ed85e12721485614d9214ab2b0a5c12a5593906e1e6c1a05537881a54dc208559184024ac246cc4e90ace563c46c8512ab1f13a424e841aab1b023404591a300620582ac5c04d02de1c5a98fc255263e095a9afc08d26bd4aa607c80d9276e4aa2ac2c44b0b89560e28d8506aaff0a3c0bd8716aafb01043e2871700161002380c757001a1c02abcc2c329d100a602481010912023c014840eaabf0404aaf40ad815a02ac304557788de553aab9c4892a9d55c61798036aadb00d412b556787ce53aaab2c0fb097d55760de8036aab3184c22d847aa45f05fc91755578de247a2910c6c524414f5e2a593d6835306b40d491c6aaa7116423d50378a0e40dc28055518b3a166c33b850128bf112c215544f946e287c2ad8a40a7ab038c39683b5019d4f2e3948741019600340a153b5877e4c8a94cc67b28bd0e161538384a4c718cc2e252618c66192a84dc19b0e9a1cd284ac10d2769424e0fc85389eef10f41f1849d2a5104e60b493ca81a306041a6815c8007386470d81391f5a000cabf90988007034493080330006023494c80d084b3484caa240d181a2)) (q (ReplayFast.packedGroup 6 0x2cd659a856116395b861d996e0aec744fc8ec5761857a03ac15c535b8c224c422f4c50d26b50ace2f482b2aebf0ecc8eb89fcaeaf1a6cb6c575589b63e12416c3ff1059594e1539652ada721fc42687e9109e1f6c26283ff2ab2159c26f562b87fe183cb1552bf896e4afab1ac4c32c695aa60d392f0ad0313141ff84e2a087410c8295357821a05a49ab56358a1a137ab15c4ab1059586e1ff962b265154ce26f82212d51525e2629634a6071a74b6952dda6064b0296dd5fb23564752957c4a92d0148ce10c81310e6a1cec3a691a1000a066a8dbd1bd236e4cd2902c3c30dd130ee3478c3a85670acc23f4c458956116496e4c3b8c6a307261bd4970bad2c1634692da93fb2c144fe4c2f889a10b260ec6192a664a3c2d78647182348143574b05982230ec58286f9188a30dcbab8c1d185d31166088c3b255e2c12621c61b0dee1a349194c29a2e25cda60ec55b18392c166218b0518763046aab8c452eae155c6174b05aeaa5d5c6178b050aba30da582cc292c3630448ea8847227e5d5c617869b16095d6e28d86fd251d5d5ebad8c3b0dea311460e855f2ead5d7637b86d6aeb75d542ac8c1caeb30b8c3458836a88b1a74a224b05adb22c12babc5b1186d5d56aab8c44aea70a4cba8c23b234548a613e9228a7db1d143b993ecae9f024c064574da82e0572ba5c68d0dad5d2635484fb0cf9409e85b8f7b09b642a27b5d027205e136c7b5574785fe0e72861c3d5218504d60ba810f02695ca689e83ff2c555aa628584db2e51236621c88d88dbf1b7c2a296a8ae8b04fc0f4570fa2a60924b87884cad6b5ad4423436586ca5322ba1c10d0e315956b2a8edeae83116c402532f8f521c2c99791f48ecb09f43b256b58d765ad28c4c6c32311498630c9260ae1b15049f4568b8d865c32994c6872651170634c85c0a6771804b45513d8d0e44f2419c61126751b7e2a283a303620e6c33786df10653b8e308933b04923b8ab9fc61d0c915cf60b88718ae775b2c07c8210ae73183cb9945ed8bda1b92957c549034e4abab9bc453097d5cd62538a12abd34ab4af44695874a152434a5697898a130c66c461f8c3e5a5ab99c3ff2e595cc6427972f8fb65cb2416c45910595cb625595528dbf17cc36f51f7a3ee433ab95c09b27411bd637a91e8ae5311ec254858aa74705a49d15727834e082a9d1c10d27455c96153837ca5bf4b7c36646dd8a921b72a55c5452dcd199e3ce8666a2bb18cc8ae84870c951b6e0b794aa8d2b1a5436d5723888e1c5a97dd1bd23ae18b46554135a5f604d23b2c22b0eca0932b90c477232d4abe29b85390cda4abab69c2e707725b4ab8fc5f30bf61922b8ec1192bcd5c6e25b864e8b8b18cc21285c48d2f151c25b85888b631504b7343858c5e0e12174c59705d21c72204c6210d2e457420485b104a242cc94f9571027606840ab8128addf4a7c8e496ef006d5c5e31091c92e2e00dab8cc17d02c15c5e2048490a8b71324a2d57158c3257be34b95eeae27565c97445dd898a1772b88c2a726f15c362cd9626804b0094b8653798da20df22eed3790bba178c974570f8f260c22b86c075027d4c362c8930d10fd06f617f81bd072d5c2e8ae954f23a546be15291aeae1306040b05707854e5bd2b82c2a5269647dc1be57038d7a0a94b04c4592c11512e0dd91cb28954de635b8837107221644269378ae030acc15b8804adff3fdc1ac56fd9db24a32a53c2e5054a09241c194a706194e461dd862f054e4e42b7dc4c9267950e635c85930c4e50e2b7cd16910195bde34a83a50db15bd63188459104d594e22f9652a8b7150ca2d56f38cf60bec234853cade321343f484e0a6f34de436556efabca10241f955c3ab82570c29a56ed835e11ac29e56258b2658922e0c6270b8140f6152861520794be62ae8a2e8ff71fec38592f92bb95bae2098454add313248b0557981ca55e217dc2f905f55b9e0d3819e87d30fa4a85853cadcb038c10d56e38376067ab70c62d2d7957beb4b95eeadbf0c5c33e56dd8a6a074c29e531785420b5c98b5141a282475a981c80926055b6e8b4942cab9b05f4ae656d9876a5b3a8a3c627228d566631995989053164c315826310515666acc915cadaf54345a656d587660ed457745e78d72179ab69d5972b755b461d191e0ad4f1af43d496a6ad9f18bc8de56c98362566a0dcc1b9145d50fe31796c8a72718bca128846a6a756fc16b93528ccf1eac9c945e78bce199c41c92012727216ca1f45e78bce4e4ab5cd6b9187e0ed458056cd876a2712b65c211041a029406c56c98c5a2c7aad0d5a1105d5b1e52496c594725b0e2af8a16ad834384a9d8ef4ad7f43cc87084db1f195af630a92e8a76b06949da56bb8cda1422b5cc3af075a2d32b5bc29305bd5ad62c9845f2c495ace0ef8e70ad6306c499156af873e47bab56c4b508215aae40483daad5306c489c43c5878a1ba2b00c3c303765802b53d66f106d5a961d689c4ad47069cacd56a1878a1baab4fc44f082958ee08681692c754ad695a8144ab470b5cad1569d831a089ab4dc2ef027a0db4195569988a21052416c82d2aa55a5e02480470b6d57beaf785b0ad2b0f0cb43500f9da2404c23b900ead27119424b5691909a1fa426f568f830e04fab0ec61525820b5c150961d109d456e30c864b22b616c2b46c6cd0f32214a981c3b12605) (q (ReplayFast.packedGroup 6 0x192c25a86490dfa49ac2c7860d0952262c9b18ca318ea596c6645363941e287c7a1c84f0fb61834b998a2a9317213c3ed85f70bde173c32584b5089e112c32486ab0dfa0dbca6f926b0b1e12a41ae933b12f6262c6428c5d19231834b9685a3074e37aa4c5c84d0f26213c3ed860d174a30fc6518c7505ca3d0caa9497b909e1f6c306897b1946596c63a497b909a1e4c2ff867712f62de46098c4f05ca15447a18c6f2dba39424bdc84d0fd2213c3ed86812e725b4c1ff963519365134648458f8bde17dc2e786490c9649ac2cc898713161bf43558cff199a4cd4427858f218e112c65485510aaa33dca268ce28b1f166c2cc8d07130e163c25c8ca9159a31dc31497032fa524862cc859d089e4f3c8634865889e52622e7c2d306ba49ac2ff85990bde166cbec95a3009200e443280c7130e264c37e86ab0c8a173c43f897b26c6213c429894f12421f6c38783ff2e720f7c73f93811cf95f6633c859913163c641d4961f9ee621faad1d361291e19141b782d306ba1664412961f174e2b345a995a32fa7310499d8a4eadaf4b04ad995beac3f1aac37e836f24d6180433c961f2dae5ee60d4839aadaf1a043068e5f0d9639646e188470ada45a45d296d7187d587e93586810c1a0dbc1ae86010cf20e9c36588530e1e06a4b0f839ca91f17dc2f786472462041c863526b8bee17bc335899d1332523c323864921061abc918810724d5523e3358599133226742ff86010cf21bf4be98bad06de599cbec97dd2fc20cb4bdc91c7291e2954a4181a31fee079c1aa8359040e02baa47c5ff0c02523c0ed81c5015d5ee65d6836f0cf219ac196859914aa0554bdc57e183ae5f7e0f29482afbb26744cc866b0dfa5f4c5d697d906de19e4bdd832d272a045c0f097dca72b166c2cf8d5927295f7633586fd2fa62eb44ce89992fb20dbc33c97bb065a072c94d839f2ed60d541ac97db840e0f32a52d4a51b6d5f66b33836f0cd619e42cc859f0652569433c866b06565ef4a4794232fab07540e0929aafa7166418197d52fb252a4be957d98dfa19ac35997d906064e342cc97d3afa637aabecc9990b3234242fb85ef0c965ef40c68105044e4cec5ab8c4705a22b42bebd7c706b15f5618183a713324cec52a57d39a12092456848578bfe17bc42b51f38b3e16748f957d185ca0c22be7c2e50e395f366b184db1c3d5f2e1248df6af93077424857c783fa089abe2c6770cf219c433581fd03f24a8a8f9c1ab23e55f0e2158508af83071c1cd548f831a03dc33c822703fe523abdfccb7190a156c66057bda9ce370abddc5990b3e5692bdccff727295ede33586aeaf6b0b9434482a504924a3440c8308af6737d42d18e8086cb37246988da701d205c41b254e3823e538a6e3ce371c3a0f5c6e352198bea17f432451e7855e06dcae84fff820648727f7c45324313b567f78fff056a3b528edd0330ad644ba139d121077e479c17b91db052a3c640d2839d04e617d495086a728815ebe85c97af221109cebc28272af5f0f548195121834a0efc0ad807b003603641094f41863a0de2485cf41094e4482483d7af1216241c37a8912920f5ebc48589030ac2146c48357af80b20154bd789092f66132428457b38aca5eb2bd8c4c92f455ebeaab855312255eb603c80750a4d5eae385887eab8b57048b695c4aad31134ab48860af530a548d157a7854218541da862f0d72116c40f884f108e201489f865b2d9d47f615091fcaf4b1a741d98eb8af47015402c8508ac93097cb2452b9a572032abd0c1a7238958063429780a03b159c80e55e18376580433d95e0ac7b024cb1e579f89464e7abcec16f274158ae1ea90dca633045c98c556f80b255ba86fc2a52c553e2e10194fa8e23437c7c584db21dd17961d7942c85a3543438895be85970b442f282ca929b18ac4a6579b854a0eecbccc62f0f4d5e5e1aa820306b10e6606b92b1073159d60589674ad1720d4b4591c508d65bcabcac44b08595e4e172868526f15e4632c86caa36b1a7c8da56738d221b0c2ff846b2ce50cbe0ec832eacfb1b0cb3e853cacff1a4436184c92cfe47122f3c4c30d36179abbcc4cf09a217ccbbc4857817e1262368c5910c1a474443f46638da20e0a330c6610caa196c3318856aec75d8c423578fa3aa49cc994578d909e5e2e93c8832ab771a04add538f854a0ebc3d3c7a72f1619649c7578ba37a194c3d352ed8c1e4bb2bc4c61b2ded25361db90cf04c6253416657878d224ab48d1829506515e1617e82ad07395e0e2958804af030d7c96e51f18c5e47c440487b5284b194ca12482985420b5c414577f856a34728dac62923695c4e3c99388813f027c01b56278d86589aacec6650cba195c1d795972e265674365577d8d22011c022832caef70694965515f8d22508c09d938b22bd494e92c9252aef311acaf751018ad64402bbbc617057157a68e995e90b8d5dd639c870500b604c2b15c5912c5548a60279228a3d718d48f555e1abc21baa404d2c1101247c2919c10f24654d6e2c8935aae0f1af4b835773846e0ac2bb8d771092114fe30e84b708ca14fc24844818902191abb8c1e709295dbe3238649020e12fabb6d0a90b46412228ec66d0a3a0544281576b81f25ada8d6c1f728d520d6b7491ad089a20d2bb4c26f10a95d9e2ac8557182d4b961ff91d525ca4bcabb2c5591831) (ReplayFast.packedGroup 6 0x31c09a80290b32166c72884411a2237ac72f82890b46135426c8d07180234242ec86cd0d42207442688470ece4c5417482e3049936ce063813505b6459c4784d778b46357e6f984db1abd23c62cc8ccd298a394216dc5990b3e4e2a063c6ab031e04d401485f70bde166c2cf859d0cd6191c32486d927e20a6c08382752a4a008c06380372ade265c70985bd1d2504d675a86ab11e239a414a8e11009e0a6c71482991bee09ec7418ea9087e01042cc91b11aee136c6668aad04920b6c15a81351a7e073c6d948f1805223c40c38f411cd123c62cf859b005209d47088ea91d0635dc26d88f1166548c6480899704c623428e0d49b1ab537e675a8e850b4637e20dbd4a51bb506ce0d981b7238d459e72f8e5109b6359a6dad7cd1c4935e66bc94ad1b69244e30086792f7123c6668826317c522b60c0952501a1173e0ff917e861f00a430086790b3e16744678af511a20eac58491c1073904ee41996f9285900a6014866b0dee1abc09d80290cd61bdc2f786d907460dcc01486f70bde17dc32392310b3219ac841810724360c3c1b7835d05a6173ca4789112f6a23b22e7c8f12f6a244a187c0290dee22a4456948e827700a437b9362805349ac2e7830f0052078c7564029a2ce173c09d859906e20dcc014936d254717dc2f7864aa2cf173c058804302760c3c2fb85990bde35dc741936d0c92192c35586fd02023aa426d8ccd12a23324306887f218e213c25a87db18ba459c6424d279a56394423b8e588b9f0c3c09d85cf06de0e9c73445cf82760c3c30086791a4e01ec03993cf03520e6c1ce834d2546173c09d52a380e601ec33b86790ce219ac07c92a3236307947564db78bee17bc3234d27a79e04ec90e85cf861e1664a6f836f0b9e2d4cbe58ae28b9f0c3c16b8e2882b334746dd82b51b6d04ee0ac813b2f7a173c0f394828b9f173c33c866b02b204ec8d8832d2f7a0e9c9e78d271c8e36ec6f28d6307a60c1c6e383bf13bd4f3e454933b1369391e1eb977f1b6d04ee1878e69272a173ca6d86790cd6391c1d3977d065a072c09d81e125365dacbed83549c8f4e542e7830f0c020e7c72395d1234a52444ef4e47a9b619e41c581a906aa01ecb5b41598b36167c0ac8d5902b24e5408185cf29b60c3c33c835503fa391c16f538182060b7a723c3a9042a180433c859900fe0f340d4839b2596075ca488a71174e2eb45718681101105661878e690b9e056472386790cd6075c19693cf239e0214044822682b34d8ca6d867906aa0d640bf81fd0dfa089c03d80f701fa07140ef91f325360564a2753638bee17bc3244f439c4e37d415a8d3a9a4f38546f382b51a4d391e2fb85ef0c92160c32545cf8b9e17dc2f797bb0c95173e4a785cf0afe4e024a7c66b0d65173e1878ddb0cd61abc322948c861f166c335926b061e1acc357850b0dfa173c4a784a91c8e3d0c9b18d0310fe2144386856ea703011c22994db0cf204140c6808f05225f5c1aa53638cd61acc35786fd1e86114c33c85990b3e095c7fb808501120d541ac8de32f8e52527a1c2410cd61acc22986af0c8a1a0430686fd10fe213c93c85a90082110433c85990b36167c12b8ff704f60d646f18e3b132a175c68187f70432085c0374e3b9c760f5c71085bd1bf538ee6fe85bd1c75391e187866b0d66253c35786450b9e19e4723932d065a075c9b14e47861e19ac4a786af0c8a391c7a191b1afbe5ef27a1c1d703b2398a723c30f0cd61acca3886af129e49ac2e786810dfa18047238215020a089c9e7827123622b8c5388b6b075a2022723c66b061e1abc4a786452702173c3598f431b7636dc72382b514e13d0ea248f4329114e069c0830f0cd61acca3886af129e49ac2e786810dfa041411393cf04e22b8cb0e8a70a79f18040e295d1074d4e06335830f0d5e253c32285cf0d664d8ea249489294a3d0e1eb898b9bca168c70f494f8b9e19ac18786af0dfa1acc2fb85ef0c964e540c1894f1bc65eeca2485f70bde192c2cd859f1ab25224a609395066619e41aa8c911315378e2cd859d09fa10b2648c1032f8d253e187866b0d6617dc2f7864b272a060c2e786af0dfa0ccc2cd859f010e02342198451089a253c6ac97c72f7652244c5c28f298652940bb8985009e262c6f88def01e216f461b498b8b4608ac73e8e7b01e254124c2cde30b4638124a7c6790b36167ca2345cfa4d60c3c2cc866b0d5e1bf467f8989130a1acc2fb86790bde173c32582d3159a207c429870f129e11144bd835507520f741ec80f1042e0a3c9b4497b8b36167c6ac494f9c7a3a641479449298239640ef8dcf0432085c9b445cfa4d60c3c2cc866b0d5e1bf467f86b30a1612a4322894f0b9e15ba4a7c59919fe17fc33b94e72dba33dc490c5511951173e403870b266a33322c7c1a907390c3e2f785f70b9e1924355836f29be49ac2c786810c1a192c1ae887f109e213493c8793192224844bd88ed1152253c1248df30b52136c1874921809224824bdc98b0bde17dc2e7864b06ba49ac64890c7097225ea648d7d911a20b5c456497b909e1e044c585ef0bee173c32486ab0dfa0dbc2c7864b09520d74935859b0b3a10ac648897b26764d8c5a68ba52b7e2b22648c84f0fb617bc2fb85cf0c921bf41b794df0b1e49ac62e8c851992324499d8f429317163c935887f109e1f6c2fb85ef0b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c4c884e522fa5eec71d844d0855139601481350b4e2d942cc8c010742031c33586b30a161bf45fe86f7180a21fc428870d10a61c3c4c8821509ca1914a41944903ce29f4a448e471315139601481350b323004063866b0d66142c43f884d0fd2213c93c85f70bfe17bc32582d32c3e5124bb88bc909ca2f8a4c8c5f70bde15bc95783dc8b4f04d41d080c70cd61acca2480c70cf219ac19680290b3238a460043a1805204d42cc8c011cf2169c6028a7d1cd20e846fb8249074a2d921d0c5990b3e096c1d083c88b4f00a409a8599180239a443f884f24f2169c12091b10052166460080c70cf219aca48905f16c909d62cd859f052609d24c4d77d11d925e6abe87228b4b031cbdb4119af1a21fa052c0450b3e16740528119006d0afe1529378826b04d415f85a5073e29942cc8b53018e167c12d883b15c5169609a85a516ae16645a986811612595453247e1840e04a22d2c5a50bde19acbae45a5857e1b54063916a857f392c15f802907910afe0638e350b4a00a415f835f11da244a15fc6790c020e6c71a85a50b3619acbbe8329065606cc8be82be8b4b015402b85a4858f36046cc85bd1b1d0afe98c85a4826b00a415f83c91c96166c2cf802904f20afc1e48e0304c6031c71b835f175604d41d28d0a826b166c014859f04f20afc1e48e030b32098c68395bd02690afe15f82c72f761f84131859b0b32341c33c86010736031c1cf8bab159e20ee1af82491bcd1f8633c8601058e0e6c15f82d30b36167c0148279018e16646fe835f07460e7c5388bab174e2eb4150862b059a5eac3c342c78b36167c0148279058e380c1c58e00858f00a42cd923104c6264c0d442bf818e00a42cd82bf2462098c4c982c703660f3c6e38e1d28d60b0c6a542c78b36098c01480c70c0219e41ce83cf058e38541af977b17550b1e2cd826305ae2b3a15fc59b0b3e00a413c8e031bf60f3c700838b0b36167c01482791b3e34340638dfd0cee19e42cc866b07ae0b5c7098db903fe350cb3e82bf058e2b3456086f70a561b4456845a59b120cec700413593fa098c58440c7818e04d433594490d5904d637e81348617022c0468378826b04d406380290616022c04683790b3216749eb8412826b00a46d9859b026a342c063830b089251249b78d050cee334c286850119d114464c48e86865f1f846e5430ba932031a09ac0c72892031c2cc9485026a0cbc169829b0a2216941858e8a8b4b10ec21c8ea88a23166c2cc8d070d02183468180291b660b6c39080c707ea0d7443f884f10a649e438785a50bae1fdc288859b0b32341c0148c030c02587c1d483ab264a27f2288c99513220d741bc816700de08641ef432f818e17dc2f788650c9504d606380291b664dbc1858135065e21944c4432f887201440148db305b61c8406385f70bfe19e42cc85ef0b3a19ac254864b053652640458379082611bc24b832f23021f82197c1790ada03c44bc9226826b00a46d980c719ce2624288854d0bee17bc0638ce70c960a6c0148db31312526404583790a2210e402882db0e420fd433c85990cd611bc09a87e103be0cba09ac56d107603c44bc813499cf16642ce949293133a742de8e088a230b6c0148db30bee19e42f7866b0952192c14d85110ada1f840c581df065e0de23f0cdb90b7a376a288c0c70b321674288846f082514462a18c748617031c2cc859d08263a342a180c72932113c743859d0b32104c746848f1a6603b423782db1bde00fc0148db31c0e013c74884470e420fd42b38cc9026b1a0c67f8cf1096621fc26287e1109a1c5c3f4817509c5031e063813505d30c6ca544135818e0d7401485f70b3217bc6738c01026a04ac18e8eb5174e0a6c17186490dee3424342968d061504d617486ab05d200a42cc8ce71802166c68389891b661c84a6180c7026a333437e8cff1aee37e42888d131ae2137426b8ea50daa342499a85d9109a207498a876705c6357a288c4db0a2235cc9b4821903be356a6fccd771ad639fc0ba8e8126d208640ef8dc89aef11042238e7e9abf34446af94f71c1a136c6b04d119bda53dc7024ce785d2166c09a80291b6626140638df91d6a344426a85bd087619dc3558cd10dfa35dc6818e7f0a1a1bdc6738e930a0a0c0c0c083789d6b061c7a04e938b36342c3408029180636cc4c2872106ba334435585d71aee206c40e8ded0ec61d9c115826725ba4d9a6fcc3751d2604d40148db3130a37e426a85bd0b3617bc2fb829b0c9233443438c030876013c39094c3018e0d745d586f70d560b8c6858d771ad65eccb8781e703a6077c1b24e93826a031c714c1e52f6537e62fb85ef053619240468135005236cc4c280c70b3616743558d11085a0c748d2949e9b67166c2cf94789a23031c17486ab297604d42cd804f050634446688d770dfa35ac73f8d03088e05d4bd985d70fee077c03782192949344617486fd05d200a406386ab026a1bdc2e6828306ba17dc2f78d111b6614a4bd981d303be52946f9808b011a112c1bc864b06060e7c1698df9187e2ff468283ab2c3d37e6a6594bb29c248cca584df38b3616742154db38a9a5eca688c5ff0bde23c62cd859d28be5dc226cc42b1cf5135673d85a31bdd0ba62f785f70c925eec3238107053600a49f885992526063c6fc921a818f19ac06386ad026a36cca5c88f10dee) (ReplayFast.packedGroup 6 0x136604e940c86cb031c4c580c71cfa0d940668e3902e600f48d0804f1c0a136404691ce89b300f40638e7d06ca033471c8173234201446f98e7a86cb10cc22184370ed639fa063c0cd1c7205cc09586790cd613646d3810f018e0c0c19681312f761cd470f872906ca35342cc95791fee38121b2c0cd025619e433580c7065a5eec70f8e390b32167c07d83d707a237247428e7303fe160c113808904ad031e0668e39018e0d946e440c7819a38e40b9859b0b3e1f840638d591c091f864c98ded09b2369c08780cd1c7205cc3f081310e761c9470f89911a620ad448049938b32167c12d4901812a03ac05c47e1819a38e42cc859f0b9b0c1c12d8dec89b313646af8dc889b3033471c836587ae1362066c0cd01bb2b9472840cd819a484c6d383651a62173470f80dd1a2117360758d45298d03766d383651a62037406692132992351426cce1f0c8a3a121b2cda7021e17340668737132237240b88131060652a46f684d906ca0a2474144d98b3616742198e83087613622e6c04f0b9a36cc702436586ca4db470f4365807a37240b880ef0e2e1d6c10d85691b1d0376095803d0cee19e42cf859d12023814027898b1a86387c13f89931b9205c41ea8e731ae20b0c6a6805301ba0d9402180f5013a00dc3f080d686cb03744c989011c0a350c70f827f009e530401e8d311a8a0d9206ecd431c3e2404702803d009e262c13f89931b9205c41ea8e731ae20b0c6a6820501b9363e73f86ab1d0935c6a6087170e5a1e346a28e511a6217fc2f79771039e4dfc6d394e91a99264e6a18e1f019a262c90989931a8a531c6d38d5f838e3a026a2c5990b3e0ad46af4d439b1e4d946a6936d1a62024c06689011c0a262c02794c11cfa484c01e81712f7637b4a91827d0e2e1d6c39680cb0956086a688cfff1b91244e0878912980717fc2f781e709224dfa572c1d31d01262e73e80e701da03c46a68d3113163722480c295239d03363a180cd15ca36ca066c0cd1b1a1d0c6a2882a8b4b139c41540cd8e56300c73985a51a22387c06684330536060448083791c0a013c3b8803d0b32167cad28ded045609f41338e830b7a39ec226844b1cfe39f40ba8d710e2522b6070974e819b033414d818100aa22b404781fd040e010c6e48d4d1a62350cba740cd8b36167404380f9020e03fc6a68e7d1a62033424f84d89a23300c7398d1101be03ac07780e51a6237246a6809d03fa035a688ce05180639cc480803d0bee3a0c68887a102e205d46e48e7f03fa1aac6ccc6e5079d16966018e7303022404702804f007a169470f827f05863534103815d0056035c06f80f701f637240b894c10e2516966018e7312021cac14d83310606555c01483cf0b4a081c1018dc91a9a369c6a193710ab251f2601cc031c3e0f546c7cdc91ca2077c7404d1383f6089a601ce85053606044808e05009e00f46898e8306f21aac1418e7f02ea1c4c6018d718cf216642cf866b01e203b46e48d312b4a4602480ce050ee20ccc480834d1d060a0c6b882650456537c6f64d719ce617dc37583b50051357e9c58dec9a9737b4bdd8e1e92030ccc3a189009a8b139c2cd859d09da13cc73f8c2f1cf52b961a783331203533c6c647a1809e0a0c38945cd809e0134702834f1b19031e06381030b9a0ccc19d83351b1a39cc0bf85a52f8e1bd41e745a583fa07ec73985a51a991736bdd8e831bda08ac140835d0b3616743359381011a1acc57283690f421d043b182690b7a39ec2168de309ce05246c640c79d0a1734480816702ee05ec0b68dc91cfe36342c08055022e031c0fd9208920324046a28d4b05025eec0278ded298608ac9634d459a961734140804f0b32167c199833b066a363473981172632351410382031b9235346d395a502ee350ca7494c32615352e74286452981350e07180e91a9a34c41038d0d813a037c06b45cd8b9a37241ae97bb1a1a0cec6c68d6b1bda08ac335817329760a0402789011a261c243b182671d0616f473d8d43089a1aca6a1c59b0b3a10b46f184e71cfe15a4ac44d139d0634462198d7708761dae6f18e7a8b9b5eec6868d6b1bda0c1c115817329760a0412f804f1a8a042c09887350e761d8c3b582671a2224048d085cd1d0534366b58173050237b4115830704ca1d8c3d0836899cf04349534ae586064e346898dec932b1ceca6091a092030a04033806315ca37b411589951c3e339c6a18dc90ec624041328d8d06660cd46a2817f1ce6045c08f8c9103fa35ac6d3856502c6139ca83873f0fca145c73f8d0d0afe35340738e7c9a87339c6e48d431a9a03844c94d4586660cec19a8d8d1ce605fc0fe815c9a87339c6e487a115ca37b403182811a1a39cc19a83691a27394418381d71ad534360ff913a99cf03c47428c038c8a39f2572d7bb1c3e265607780eb1b92264e698899183b639424c5c5ff0bde5f249bf491382e204c2480c281067609923ddc1a3238d169e1d98ae48b4b166c2cf82c904f23812272c6890d0a2b2a1d0c7bb23ad0c3e07180ef1a89031e02297d4805300a406383b1018e0ea418789cc826b0eac500402980522bd401488ff1202031c1d486010cf24f441ce81b313d9031e2d280c7005204d447f8901122600a41e48e4a818f00a409a859b1806166460083a10dee301437e8bfd018e19ac359850b0b3a21fc42888530e1a)) (q (ReplayFast.packedGroup 6 0xed403f801f23460124955885511f114fe29f8863266a213c423878122d2411443388b7115e50b44454867a08a18bc4338877854e47e2433c0492556243446a95bf112114fe99a8847227e14fc45e856110ce4484460453f90c614fcb6c88710d36236a29fc04925561b8443896d90d3614fc4ad89171a622252438c8710d325b62438d12111062154438855f0ab221dc43d86fd2cd2146c1a786b4913b2274341807f003e0ccc8d188551196189c34e83b32d7a222a44ed1d910b21c2c02492ab0d0622743654d3385c6300a698c3ff1a3134be27e85269a430d74b0f46218dee5e222dbc047009218842db49298c3624a268dc2e726f134668a992732299345ebd28d1584be2152643c0492556260a2d9c04d1a95138e30c85b2860b0c1427148f3809a4ada438c871224223ca601c59124892ffe23b95228dcb15cc3724bf1a04a40c25efc1771f01262647682ef13112586486861f121d2276306861511390afe30a82be92af024c07089912e9d254e34392749273088410649298dee5d2a419d6fd106514fe4b08049127224a44a985590a7e255a49ccbdf0aba156c49c4bdf92c2157c4944bc78d220bbcb13469387fe453230fc6930c3d1ec63d8942c976721d42b088728e7b21cc2af887881530364017802d014e02a48c796470855170e36d80d90b86119c05386088db703ec22594f90855144639e9506861f183ca1a4185830a0294187851103ce370a288c0a51bad0c3e6988185814a018c06383f5061e03ac28881850a0a033436d8e211b76360c71284ef1c4e07646b18db5021a500405b8aa296b3136c84a46db830a14442e7c6452525141633b8c870a090cbe708833b1c890616288832f061e03ac07080ed014a037c06386790cd6373c6c88d4f1c463a544bd8e090b9e38f49ca833b0db606146b697bb065a136c6f8830716b11b6e74a8d910bee19dc3008679044e07fc0fb85030dd61b6c73a45cf92f6382474a8d910bee19dc30086790316173c1138e7506b607dc19e85030dd61b6e1ce84ed17660ebc01445118db60c3c07680eb1c4603846a7897b1c12014c0528dcf031a364419780df0bee19dc33c859b0cd6300c040844d0a222f1c2e78d591cea0d6cb3e833d0d561424372925917e12f1e18780ed01d6388c4bd8e091b22031c1fa85ff0bde12542cc859b1c7a4e5419d8bff178e0ffc5ef4c0392f63824029818d1b22031c2cc859b0b3a10ac6019215011e38f49ca8297067637c474e85110b462ffa601c01b01b11b6e19784530db637bc0c686771805261606383f50b462614a44833b1afd338632286ae9807142429346db861e03ac0528dbb0c8a377a197c30f014a0cbc36d857f0ae2375a36dc0ed014a373c2c08ea0865f19dc281830f014a300c36d8ce11a2a0cbc6bd85791b2d34566e985791d49338606383f50bfe17bc24c85790aee377a197c56501d602940318067018e16642cd8d151b76372c4bd83e309de0cbc20f8c6519c21f341ff87ef0a2534562c185791d611b6e2b2830f01c203b405280c707ea17fc2f784951b9e36446a78e950442019c06f86db256236a236dc4ed018e166408986db14620ffc5034c878896527a601c59b0b3a10c2525c74102890c3e69d80a51a3a077c69540a580ce031c07480e3061e300c69a8d1512f634fc6918def1a660f8c2de8a4b1a32029468d8113190e107c9fa94a2990f37bc2798d32814b031c6f78d3307c6029468b84f3169f556c4154a4b81d2300c1878d351a7e038c68a897b1a4637bc69985bd169e014ca718a4a969f031c2cc859b008e26042d18d209497300c074830f01c634544bd8d231a6a34fc6f78d330b7a031c2cc859b2f7634842d18b4f040e292a5a7c5f70c0219e42cc859b1a5e0e744fe86eb190e2d3a601cd5701e235c406383f5180639626abc0e31be60c3c3228d569bf3019c03287bf0ba9135606383f509aa16f44c24df3813a037c06c4def8b361674a2f4ded840e035a6f3c3e308353496b268142861f03bc078830f1a4a388c713848b26fd36e613d828d051236e26f2c3030b32167c183825b1be1378e08794f09b9310dc8d0486588764682063c0c7289221926dcc5990b3e095c6f24da781f2545212cc2590e2535166c78d452941367e087871890cb031c4328d9e9a4b03bc0748d249b2b05e40b58d949b3f17dc2f7864b018e253c9b094989b1f01440278e069b1b00ac0aa80d69a87350c7464d7181e253526b5c2790539231e18191a4916b1bc41e448b183f65732446c0531aa520ee2cc888d118e22c441d88b49abf18448274d598f76089a6a6c5592d8d1eee0d087ba9a9705a4ba147318eee1cc26a2c34f1b65350e75284ef1b2d34c60ee81db1cc5344674684f31b2d321e1dd802895cb321c79c499582fe4d0a4c9c055023e027a4c8d3a50171262e2268de28fc305143a5876b8fca145a2e6c0e92a810d9633b832b80aa016428240dd88a6149a063c0c71d01029602980a4819b166c2ce9794818f031c6b581e51ca1031e06380cd1c720a2c1438d4a818f031c0668e3902e603746c6810d06ca04c44c5832a86cb033471c85990b3e0c0c2e6432b809a033471c8173007a265206ec0cd1c720d9439d832b1bda541c06e8da6813f167c2ce8043013d0cae0668e3902e60d9439d812b0cf219ac4c98303065604c40878ae51b4d) (q (ReplayFast.packedGroup 6 0x6c9264e29803648ba712c01b2ae1388e00d92149c43006c94c4e1f803647ba70ec01b28b906ae00d81aa9c2b006ca6b41b5803606d2709c01b2395384600d93209c0f006c94f4e0580364a82701c01b2529380600d929a9bfb006c8634dfb803647ea6f9c01b2469209600d8824908b006c4224df18036482a6f6c01b2271379e00d91c89bc7006c8e348438036210a6efc01b231500de00d8036811f006c0474db5838236d26e5cee9215e11dc8534dc9961e0b5c5454db5aaae07e40e2933f079d36a677a82b520b1364631a83ce9b074c1435a4d7f873e0ca241bc5910d120b8c41b4d71846a569430c931e9adb006c22992029ac705b40a14d5f807a5dd26acc6332bd1355e34396d291eb014447a407f888601fa6a7c03f24513536307965a8bc3159492942b38bc20aca6a5c03122bd34fe35d9652929b1a14b8748d58d022532055c0ab11a922f602888bc8c8751243214d358c1a56ea690c6e11a9904d61d98134990f1a1cb404c118c1e5ca2582c60f2c351fee34187fa8ffb183c3fe48fb82d223ea4ccc4351bcd011e2268046931f03e46f643fb84fa0fea4c4c0e329d1261e1e195e093071a44b4d49818d224c024bac69124412586348942286531a4419446698cd219ac336832292b7061c0c486b4929b1adc98645dd8d0617724a3c699287124fe30e915c922f1a24a5349158d0a5682488c6192b31243e1d995ca921b1bf4ad8490587ce558247fc28327f523f6a8f856b248523ee086813091f30d3c96748f581e23722476c477112922de0b4810d09e622dca57407f8ace01fa474d01b07a64302472d7632449237600d81b122a9163e00d86010b1d236e34691be90d30ed443448d792de154449e48d580360ab4aae432d8d220cb2467c09b01c61cd439b87290e9a1d649b8819b0aa2086a466c6a7282d232e07b917e918b3534460d6c70aa2290245fc4f32a8122f621d878484b300ec12c48bb81c6378a45bc72f0fa6032c008841a91670a1416083fa915f00ec076871491530a6418f94572b4d229621e804101e205dc38948a38076038438446438312114429386a9229e0c8cad384cb2a6d0fb61f68642913b1584516489581d25512449c43d088a4432448c03d00763b02447cccd05a22cca419c2a505ca09243448611109e213442392790f021e4c8b4914d05725d84be8830d0706110414581731b3d04ee34482a510663b8c1e8813a9117222c81183d12015222e1eb90c2910710fc200487b949227a41dc89f890e30604969974c90d70d3419886912e99218e10196068f0b00fc9a646d182de05122efc7af24021ffc429852d0bbe1b3a271c6fd2e3510b600d842c88eb006c608442da42a1aba040c619278501fe0ba84ed0a2e49a4415407d80360154938404981ce127c067404789fa2184019842c803f440c77b847721f5007634192112bb9006eaab8049003a233c45482d7003e006c4c3401f803a233c0238911075a007c024830300fa34844c4407d803e011c00e8911119e56f447f404790d60122022c6f32409007e0248691008a011c788808108ea243c03e88fd00fe007c8d188cd0da221544c7408188ea25d4466407d90c6012203dc1d32171012603d8049115e007447686f124f6223c16b90ba8093007403d88ed115e011c024807d11ba1bc493d888f05ae5db203ec0470092138a03dc475003a0124955807b133223344c1952f0d12229416895bf0492243c3bf83c10f264e2447e407b80924aac00e807d00f601fc0409557119e486c3c288a8905f50b412491691fe51e1634296d68da30a9c4a6461f8d124caa29fc3c72a5d11d646f801d0c3e261c454853f08ea092436888ec8a7f0074454861f130e233c1d283a311da0b444884475803a233c45482d724f6011c82042b78df2186c582407184c646d2021d26d043500e61729390803b00740388785076a14fc150862f05ae20bcb6c885d0f160b34438965923fa49ec02280430072011c02486f720923dec8548eeb1c5620f414382b701c2024c0b9914908ea02ec39187390ed21c5c09b83fd29ed21c612f88e910aa218c4c7826311f920be3c2801d0d3a20bc7b688fc905f1a6434e87850c361bdca2088e510c623ea3c2c53f00e20b5c1da862f003a20bc34c87850c36187c93d80470dee5104824824913011e164c78c8710aa56fc12f877b0f0a3b32417c0710a7e0ed400e96d910ba21643c087a92b7e20bc4b08c8710cf0e8c2db453f8a7e007445285b78c361a342db453f803a14fc452448189025dba29fc3a5111e186c03883b50dee510445191d710b21ea441783a3112101c600e88cd00e214fc368c61b0d2216de37b86d88a7f007446683a500e30074466861f118a012403888bf0dee43841ff920d117501c600e88cd074622bc00e88cd0c3e23144458249116e0b942f291690d1a1bdc7f940218776219a00ec049255614fc45f853f1126007429f8871128e0a8431785b70a7e1ae443f86d1109e49e4b0e8475229a235a00ec53f003621ac45f8893128e357c482401b80e2007400d80212e2921c634288d68b6f16dc29f889290cf0a9cbcc45b78a7e219c34889150b6e251c34088bf05ae0ed481e961f120a0d74178977c90cf185429f88bf11ae18bc150868505ae0ed43d392c1242e4ba4482884711ea1a6c89f8871127d14fe44e853f1166) (ReplayFast.packedGroup 6 0x434a51451589de043428a4ed9831a149a43bc249251a3b6499443b7876e21da890c6e117ce3b725b2c2e505ce2d9276ecedd15752cde59b855d167d2f9e5f385530aae2aba5f3cac10a9e2ae2542c69d0d321a6c5f3487790ee2a12764cc310a9e30e2566c0f9011d28b65168acd14913b068908ec901e23b02890c0ed01d23d92886c2150add417612483ff20b908e611c825a905f0b9441750318aca295a7d0d73907fe40c276ec55d15612eee5dd85530aae2e3a5ddcb990aba2e425dbcba5173e153c5cb4ae58d0e1a2c5d34acda5f228e2408c61f10224532565c5a309c92b0e27687e0957b0ad47794ab38492357a447cb8d155a223c6154a2d945a29042a78a36945b155c2a98a2c94e715ac2b4912c94b308040f4487794b20ef453943b790ee0eda554c041007e00ec76e4a91976e53721a0c69d06812a0e087810d1f4106e60dc85590aae284a53dc5712e6d178692c85e094db00cc01a830094c3154c2af8a9a94af34842a98a148bc32b942f08cf0935f168c220936891b72da41718bb4913f2eec1718b6a876f29f41db8a6490ef0eec1dc8a5689cb555c56684e522762af2272c8771506227c5308aa9135e1a0c43b8a8309ca555c56683bf2cf229b453d46238c46152c46d4a618dbe2b2a272c89f152221dc54184e505ee298455e955715662b32530c541036237b41ce4877a2422b2c55486832aae2b341d786cd108e29843178876953b4f647fb90c695232b0caab8acd0ab22a72536ca6111ca2a42272ca7b221a29b48908acb09ca555c56693031506227c8aa88dd15794556aab8acd2277157c54e510da21a5a1c4d7510daaae2b345419121159644349814d7f85e235fa89cc69106de1aba1c0c2a707760e02890c9292242152456151218dee310c55e91e90aa62b327c0c4691f0144363418aa8956715745598273135d0f061e0952e8107020c1bc50c785de0dbc196413b85ca04ea822c24106ba0ca26afc4c508b60ffc9948c031026159c3ee847a98070ffc92d9328921f0ecc34e82e7121e565c42386ce97271a2c17285e69673005c1344ab586ba0cb2528c3b72b5928f61728c029467155c2ae8cee94370c6c12a441187d610424d8c10328851096149834f00fa45ec212958c8013002c0048007000a357c9de4885807603ac8d047e182de1f82404c0ed2a891296aa3847727e50916089819a84871664347867c81331a6c34c809904e6090cb688ce484871a6434d809904e60efc86382f70ca62ad4960884f10a61e2c38782431672202416b8215208a083a121c1a501331a6451e8a5114362724317869b14662214863869d0cb6194c35c8e7d13622e4c30a92c10542202416b961d109e211c41380e901321e043c582b91d9a47f4122824304d212943b994bc947b1a6450d869b1466221417b868d0746384250dc699036228f434c855f1435431e34d8699218e09cc1da8b38a18f1a641da89c897272d844ed827317253496177832899a300f40b880ef0e1131e613f93ed0e5a0324006800f1a492d560c4954a94a7128c0674939852e0ca234ac68f0d5d1986225956488eb114c23a437f8cca0dfa31bc3a30a990db631b836d0a52157caeb8d0314a61984685827313fa15245aa86fd0d2a4b445d58acf05a2341a330c27313fa334434186fd12720ea45aa8631054e1984110869718f2184c750918290032004b08493999a2056c49c93372c2118de86386369273064c49c463786da18dc37a8a4486db0db488686378de218da886c36d0aa2286c863c6352d410db61b685530aa232b2861c2912c850db682f85530aa2159492c8a1f06da24fe30d86f728810db61398c21075a056c49e85650a5232bc48a8b830d220bbc2e2826d0cae064c7b6820b296e430c04780d906da04f40168359065a07acbb58257127e153232bd62f2402177c42986570d99430e1d6891517060bbc07d80f924c232a443f884f10a61e2c387904505ae2a824c8d53501262642859c13d065942be05180c284db09b442a50a78526215282fc5510aa62c9a827c9890e620992822c0c507b20b2c1ae825f06b2081c1aa503d8c32192a750c6bb2e81263624480bf1d41259e14c837890970ebc8de88590f521c2c36686591095252e1d991d691c71a4435648c9a32a579a440c35d0d691e5e3cb8967110226342a28881125226323cbc8c913fa40f447182e5007e00f44a584c50d1658dc3cb830ca07b2204310898ca06350cc8a648c99102219c4c648a1861a206415e48819296232447188a10c2a00ec01f934b109e1e0415e829f054a27f4bbd88809193228430a803b007e454c4278781057a0a844644f51853221ae0c081fd10d51eee0b781751ea1006e00d87ba9fdf006c7f741b3803606ca0d4c01b0351409600d97c4a017006c8f94ff3803659fa7c0c01b2ce53db600d959e9e83006cab74f3980364552788c01b2d153ba600d95c49dc7006c97b4c3b803630ea60ec01b18393ad600d96408dbf006c36f4ea980365bba204c01b08113a8600d97169d3b006ca324e938036580a17dc01b05f53a1e00d916c9d0b006cae14e838036512a740c01b2de539fe00d96889cfb006cb3b4e7b80365aba73cc01b2cf539d600d933a9ce7006caf24e51803642ca723c01b2be1391600d95c685eb006c17a4e3d8036572271dc01b2b7138e600d94629c6f)))) (q (q (ReplayFast.packedGroup 6 0x3e961da83af15ed3e6e07180e91d793e0e956827905e60ca24e7c1711f0526864ef89a113ba273c8c789b69e2703ec9584f0b9e16447236cc68d0db1242e8e5890a916f3e6c89a903321723d147e191271e2603bc45b4f5381ce03cc7924f4f81d202ea79fc49d2301352624381f2976f2edc6a44f1f82e205ac7a94f13888210ec8874ecf8eae3b3c1d34f0b894e3cfa773c2432be53b4e0c785269bb3038c0748ebe86230c441d34dab912655ac6ec8daa9d9f0dec9324ec786be1ce44894ebb9d7642ea5dbc0ef176d3b0e0b581771f613aee83a85bd21553ade140907e9d671abc8ca83229d5f3d149cf8f029d4f03fc2164ea38d220c743574e9faeda42ea74dc67d0d5e0c448b94e9781f210b218bc31725cd3a3e10195129d130364105446788ce02ba73bc04d1f7d39962f785ff0921396e1e88ff89ca717bc2ff8498825319e433b81289c87045cb8c4dd991263764ab54e3f88a257b2705c1830c05378e14b93c9233a0d526f0c44d085d37762c885931a0d3766220843b22153756028804f00963c7a6e8c03d008200ec7634dbf84aa4f246df4d9f868e473c33e4d699ad2367a6d5d11f086a444a6d2c27b04ee41b26b4c0ef1ad1367e6b480f301d63b4a0dfc03d007e00ec76141b7805e06fa0acc1b702b213922e8cd9f050e0a3c83441298252378a0a5c0f1009a05ac0a585d091eb01346d2489381e2086c3ad875d0e2e23d44494d93809a36aa05ec4410b46364c05e4dcda736066211cc23904b636fe2cf867c9b630a1c147904696c316f45b04dab80a2013c7d44da5809e012c7854d9fa09a0a248654d9d80ae0a4c0474d1381ee05fc6894d938e461f142034d8b807a52fa5efcf5f17bd2b360298acc9afb3f4c77588ed2151008e01180c29aeb3f8c4328fe0864f0a5c14d83269adf1a441ba86b29ad335a407480f11dcd35a676780ed1ff535266a48f1301c23b3a6aec0e32a8135562de8b229aa3014c07a808e9a9303a40718eba9a83470caac4d3d866e58ea69bd08f20060f4c85148bb9e4a400c7bd88bb1fa524b60b8892c9a5f0164224808e9a5b003c4104d1f83020d3c0b040bd856a02f25ddc2b509c92b2e15a8aca976f03940758eb6828f04340a34957858a255a09bc171233204da496c17502d23e92452c16b02f23d3a432c05110c9180e08f81608be355d40af45d78e6e2292200c1712772367c39d800b0f8e1002257c6c30d7e159425785f10c0615a42b585d71d2e35bc0f181cd089a06242a685271a6e36ac23784e709fa22546c9872302261d14a5146038aca49542f884af09ce1b0c35f85650ad215ac2eb8e9709fa364c89687432426396c0f381d31a6e36ac2a680e92aa917c625785f11bc215946e88dd51bb224b430180ed1a3e079c6e24a4b97762eda496c44d02ce24b46978d7c925b05b43558dbe8c0711343018d7d0d8313f433ac1830a4d180e696844d1ba2180c33a84451bb919d602686731aba078c0e685271a3e367427393f90226292a339c04d007a1c242d2c7410b4a149a301c52124a912be2f884af1bb2175e2b58e9a895f180c33986c30aca1b042f085090be237842578dd11d1219d44968d411a92175c69e828f1d3d352607480e31a6e52dc6a84d4182ee34f63558e3e8baf014436086c50e2a1efc3558e9f1c7e175c1e985bd1cee382c1a983c8925b00f401d8d6f03c634da33ac43b1d3d12be30185f11bc215ac6e6849d0cea24b469684af0d5636fc0b98d5d03ca3712696c6ab1bba0a3c6df44af893a1594257492d9a8203b4a5b8d1e895f10dc02886c30d7e362c25746758d861b044968553126d180e33985650a0249522f8c5f10d861b042b285e08be33acc33a92291d46180c2f885650bf248240fd81f51a5a39940ed81d7092e35a46ba8eaf1a7a35546d884fd0d5603b404a84a301963a3c721917d0e5934b675186c30d7e15940ef81dd1a5a3524bcf8d8b88de15326b4c6c30d7e15942a685671d4d17e62fc85f10c9519d633985090a061134bd18ea30cea17e42f886c50d7e3acc6b48e650d56192c6f98297074e075c1964d698ce6142427381d903ba077c0e38d691b1634b46d28169021a02540a287432426551c40495771ca53aceb598eb2a45319cc0bf818d0a05489e61c85511841417e82f8b44877b48945da83bd15fd48961dc83bb15d9488661c83ab17e9486e9408553242b2f3c4878c189d473a6c0ef8e5a9bc33a8c2b58de0a42317bc2ff84949bab159c6ea520d893e546ca098998a11b03b438487170e521c8ca9a84ab01750c6634883190cf941de2d68414a0db4834836828d04fe41da836d20d20da0a0c846520d85020a3c1459072a0f341e413f908ea41708d48cd5205869a5c22901c1fd28a547f60c18f4098f30bdc70248b7894e22da252c2c5067a31e200acf7109b6003400a84a4a3f710dc24e88b6a3e744bc7818477223147be792849f2155472e251849d1e7947260ef85b69b5336a484f4de79bce0fcc01b51c78a36162a8dfc2a50c2a5e441be4c1d8d1e307261dc6f118751e9e15287a6a36b1a44b6f51b185760b3e9cf82cea31f1854bcd4fef80a63fba8c5c447051e56228c0c4372a5145f6147803d02e64f727afc17502f205ec7af516d893e546ca09841ca2cf00f49e2515f8202113caa6515d82f249028aac7c30e4d44ee08f95cea25b) (q (ReplayFast.packedGroup 6 0x694139973f0c9e4864948862509523774572929b06860e741d485f90d4224ec3c38851156715441718b9e9277154456093171689201e568931716ad17e62a88cf8868709cc94d839f15ca37740d2850b0cde0b841c386af06ba17e435088510f36201c886820d02820d0c1d88fa890a31c2caea933519f517e66858acf1756253468345c38c3a1b1442a92630c66446c27e84f90c961a9433e84b90b860e1c10940c1818252ac2fc80c10a3e214445b86f70d1a24a428f83a50a9649a464e8c1b16fe2a6c49bc3af105d22de49486f70d1a0e942a59269116e0ebc2af8b9919d620bc55d48b78abe30ca428c5f90182156430d86f722360e9442883af0aa6325c54c87b116f921462a98c188bf3030428f85f90e1b1bdc49483a50a9649a444745f98182186c37b911b0a3e17e461f8cf11a06328c22f86bd0dee1a3449483a50a962e94564926918ea0b941528cff0c2e589496145f98182147c2fc89290dee147c1d2854b24d2313c5728ca919362e0c55086638c2e2aca2fcc61b0dee446c494854b24d249c42a886bd19f22b046378cf70c52437a060c0c124d6094c2048c27198e15be661849b80422cb2204c5590623154c63e42539992086666085511909030693580c08213154408440c18a42142c06082190622094c64984c519421a0c99a884d0fd2137c1fec3f52556312c1ff8c9c84a718746508c1b0d064cd41d79303108e2f4489f91d704a6327a188c5210a160c442a9925d0d064cd442687e91832567426f83f5255631241ff8c94862318742a98c9918321a0c99a83af2606211c5e7913f23ae325c129d2630c6609b47a084b90c950866060862d0432157c6778c330d060ebc42586cd0cbe211c8b49725167d08662ac80c082234f9c32540c18182328c06085210a3e142c088821925560fd412983111935094e04082530a3e17e418b4311895232bc6278d4126690866285851f0a4203046568111993632bc26281110d064cd489092aa82231874088864b0bf65dc465783f524e5044626284a9097232bc49b893b127a32a40478683266a183413d8f7f10a23f8c1fe870d0ade086410b87130e6e32bc61083a715420c0c15289130262044433140c18a1603046828c3f19e21a0c2629335109a1fa426f83f5255633fc2c888b6818303042a88cfb18de042499a86132556213c1fa972e821333ec67b8c6f23864cd2060c5210a3e0c4404082531d46126c039821f018204240698409074d3a8e25c849b8aa225bc0474311a4e20c4435585210a3e49d424d808f0aa233ec99a884f0f161a0c93883a71582595494d815b05de48dc1ab826d04be0ea467c8b450c523b3224dc61d0d4a12e406085f90c96126caf984cb0cfa0b8432b93350aa2211c5a28e9ba2d2355e1d697248caf154467d43118622328c188851f0a16195c9348cad993632bc6278d571951195e944861d2236326c6108caf195a13143418593266a213c42687e909be0fd49558ca90c1a5cfc3128b27054e5e0c32b43118a42147c28583111a0a30fc6788683098a3a6c63a86130d9621343f484df07ea0ffc9558cfe9d3725fc30e911b1a06164c32784b9011e2d3469f8cff0d1e499269fc87f0c1a34fc42748b790fe18344278d3f16990c4690f851f252a15343279737010a0c5c042864f01f64a54a45921f2d320e9c34891391d461abc74d83112e9213e445b529b8aa22fd294cd20110a6154440f8cfaa52b148428f83a70d2249d432786af097249ee1ba808ea4eb15444b752738d063dfa938c551187149b6b1386a52e3d49ae26481a7238a5ec47c083a696bb0b9c1728b5c94ff303453f8c351a622da2934d21f0d1e186418b9265a9ea1a52930c60d09c920ce42788332f15251e30b845b098a251a8e1d1c32e710c5e040868f25560c5c975525b8abe306a92acf7f173e2b0468c8cf69eff131426f87e9109a154443f8ca89efb489c61f4f5bac1607aa231c463092d3c1e449817702e23df47ad8f07241a3dfa74bc0531d2d494e07c80d9040e00bcbe1524d8b8e5f0a922c18d2411118e2319620a4831324b6e523589921194b6e52338a1219ecbcb820aa1f3110421d90f8a46301540ab82071c0148bebb8854c91e319dc33c866b2cfa15342ff86770bde23c428452299f522c7a5a7c437169d45b621b916ca3e3026c47e51cf87c610d420f51cb8ad6086a7aac82b028a044c7aa5199891e553a8c0c7570eb21d0490993b1028945ce08994a2a2430fd4b484e81adda3a0288fcaed0aa62bd288ec9e30ab227b2836c0952741231646296c72062287a47ec0f111f940960ff90249f0705c48364bdfa60a3e0a5b2c17117bd227e5b2889e801303a40044a5381ce294a451c04b114522762af889ca21f09f49d3510b876a47c26a5c39f1a95432e0b49406828f05a40a34db1851636c2452c1711149286e14c8a1a8b1f19e42c74c9182fe32427f9d7b11fe541fe30794969cff00c473f483ba9b620ea12cc0e904b141b6074963c90530ec441450698e8220aa82fd33d2e9927861d883ad13c141365048a0f0aa6282a73bc0511ced3f8e36786832de13f8627e820a84a7094c1d3467382d219ca7dfd5f3290a132c2844fb1a5c6553c2844d37a3e654e2445c4a721550e3e4458d3683671b141c781b30cf93ea682f85590aa62c72122c09b04892f9e8908be71591) (ReplayFast.packedGroup 6 0x84c81881b28623043c6e641b38366084e0848213043318d48ef421382120e7c06081a5070e5e14aca80810a3e148418881031b3a21540ef827303b6084c322864108c608642e184088427042406083870622069428f810303be076ca33842d0cde0e742fa85fd276e5dbc109846f09fa449c7a284a71d5d0e1e28f852101820c440818d9d10aa077c084827303b6085494486c505a60ea41c481fd136202047df83870c8a18ec32084930c12086422b85c307ba0e843dc8aab165e332c9ad8c80870f0c440fe80c10a4204244d880811f7e040c28f827305be01dc6ce83890752215436281df03b60854169842d2d760fb424980810432170c1d091f318b108661cf8219071a32b2188c109034a030436283110d4a18ec32083872552083a1c3c1a50d8a0e1c33e84fb2552082a188c109073e1b1418888c90d1e579c01995f3018245d401891a503c20794139851f0a424b248cd8855155210ac6c985d122323c0c89a903320d603a476189ae862304240d280c10a3e0c441078e970cde4edc1ce431182120e2418884670182042428f81a5091a07aa233c10907120e1c1cf81a5018209cc362863703ce1874948944122ea45ec11f85c305a6147c32b820b08ce13f424284870c12242c3128bcb242e2dea2e1c5590b850c4628f8109034a0c440f580c10712123636291db01fe12fc31e848c862304241c4838704e6147c060839f034a142c31b81e70c3a4a44a20917522f608fc10c8ae506220fd423386579d2e19b4929446788ce082c27cc05509f613f40ab8de68623495432b8cae8213555c08489290a8a0c4408484f90a3e1a3437b83a5259a49a438683af0aa628ec4d5882f13ad1c362a989f68623042427c851f0dee0e9438692cd24d228041888cf715822d141688b9e89f30304084892903be147c34686f71d2e0edc0ad81d3041512be2a88c4e876f030449481df0a3e1a3437b8e970792074c107410982120edc1d38a570d8613245e391b50102214408483b7074e1a4452b962705c22f1c4a594d9095e5c1448789a2895f241c1fe43b782120edc51583a70d22589c1708a55266a211c8b48a011aae27321dbc50b14560e9c52a8a01079a290499a884722d221343f48683098a137c27089b507ea04ac76f92ab153a27b2084d26b02120edc25784f90aa62a9449dd18f165513e62a98c24895f154c65f43b7874e0304935810905a624ec99a84f910a61aac322863b0c821c3c4f283af07ba085425783b693cb154cbb2493ba4d64a0408448018abe307a27cc6910a3e2792084c2190a3e03045d586450c8213e408181db03be0b7c14b808108c6042465644f981822eac320863b0c8a1aac1d38f7d095e20041dbd2a9266a211c8b4884d0fd21a0c348850b076e19f426084fb09f2137c270821107ea04ac1e492ab065a3fdc91943b785c20bbc1e4820f03264b7c1c182a5076d20065688b57054e0eb467d8691255232bc49d88010cfa064c27d820a9757147c06083a70d2227964f28103159f10b403b82de93cb147c3488e970cc62794559c07700e60b7a4f2c69108ea476a49dcc4716ae0eb415282e106fa4a64657466383a644e41e4820e8183555c06043fd89920e9c7c0924081830ff40608663144921464f98a2913ca34d4513466381820ff43318a2a87fb0ff46218850916f0ebc1da89ba90a32acc06088b710a22b3c52386832d9a0304505861307fa285c31692e90d3a27a4920893b2e3d2b3e42888b701822acc4fc8a471416184c01089c4956722dc0608a48916f0ff442888b7099203045598975129613242ac97b11406274436181b1134a384c698824314312ace4a5855913e2280c3098021137d252e2ac8a1c92771a94b7d48c18be617ec32548b78182295499a884f0fb621445078613143e5cb4b9c83f52556293a428d23507fb03040d983fd018206cc2a996c28dc70fd495546638ab2284232ed6c3116e324a1fecd2114290c46572904d13be26d43318a4e84a7152c49441b39182287a060c0c1036606ec8ee97b11c2649b20d9c25303660ff41888c7e87fb15642af8cb886871a145c441b381820e8c12980c10a160d0c0d986e319421a0c366884d108e1fa489f83fd09be197426296d9167d201e1d991d923ae2d22371c0c104a60d0c139925d266a21343ce85530b862f3c42a926304be13e4bd2897516f906ce13981b30b86327c5e88ca10c4e1a641d991b68b87497499a8847227e154c64b894b179d0d0e12980c104e618b41a185c325021a0c2af8c6b17da1a741d986298c264ba22e1c55904a50d0e06081b304a609cc2ac855f19de2aec5f68ced0d061b8a129c25301820e8c1a180c104e60e7c6578bd715422e0c341835f25ba2c9a1a1c0c107460d0a0d9c61d24c618cc2e5911b0b8613e435281b28bf308441c5820a86874a240608273073e0d0c1c68d0519e231d45fe8ac9174a1a0c262934b1a620b8c4268cff262a1a3c4888d02871b214408443438182069494482730b860d0c6828cf11a062ff4564845f0c2a20a45a64343834a170c1cf928904e61b1428583430d4a214493a8ae525360e34702839d0cfa0ea426085f90c52201c5599314900f1e244269335100d214604082410cae1a0c99a8551109a2fd4b898b9e871b0e3430e839f0d8a49d45728df10c1218e4bb883f524aa195a1a1c61d073e))) (q (ReplayFast.packedGroup 6 0xa6412a4a73971629cc5474b8b94e640ba5bfd04320a62eec7774b7b846e56925aec44f25c52cbe2b48fcc962704148bf41118c3a044255ec66f06b12aae0b781751e992a6eac0802f2ac12a4622084352249192e2fa85fd0c952a3e2b3902a94af043c84d9638947b582c01695949477403472d900493af1a9c0c09530936358ac84f49af8646046ca3649ab821e426c489465181c20914328937093470cdc6b1497385ea3fc24a5c4e90872145a46dcb5d11b5249e5648a7907722a022eec5dd13f1247620a8413011a540a483d057157a426247bd1331f8613bc89348f18d0a1a0c5c6488d8d2250ba28ac4db0a29215e88285692041214634186810d0a2e2a127c24f065120ee30a92608f73182405197728e1b0a54ba846718b221af417295f92299198e346933c8cbb0b94b5346578d7a28f2324c2b51fd918f6177836f2dfe4cb2284c5b70bc23b8c28485e121de405c0bc81a703de069c7ee96a30a724dfc2418f2f23e243a231bc6270c6b18549c745e39626463c54745098a1227e428485dd935a29245238615271e18b450b45cb8f521c2c8df45c386ee49ea2c7c37706ea1232284d0ef0ad2405a27cc66d0d5912e625c85690ad644a225cd02d0ace40a2246c4b9096a023a1fec63907f9121601f804b08cf0a244d74463834e14e2216d0330ad244ca213c28d23410ff631f83ed820242ba1d0c24101010e36071924326e109be31c826e870f0a34142827f20750db678482c31ee90c5e18382b514cd0a7631c95f484df18fc304421388a6192a0cfc4532ac903060638441086a3a4200dc01b1252030400d854b0daa147c1b64109928a25cc1ff891c8037030433b97a3053a147c06094990bee17bc109801b062e1aac084864b2852520a084c0c700821664bdd92450c8a53047568e410ba2375cbd98177014a25c49b4401b8182084c805829d018e010428f94990cee19c42cc866b09ce006c18b86ab0de204246d78ead1c821104147826f1316067c746839f0b1e014411c91a5246207f410397b31ae652046eb8f071bca2e82137c0c7008206146cb804d070d067e2cd819f04dd042600d859f10ae13e408443178182084c8058316842703042ff9241053a084c37896c70a42147c06094990bde17fc917854d0972023c10986450d5619dc33885990b36167c335838d073e39d411c8d6a871b147c06094990bde17fc91782130c8a1bc435581e703a6077c14e88f102b648c45488dc6853b03042ff924105390db62fb85ef2edd0a76aab829d07fa030214ec0c10cee0db42cc86710cd60e7c11c859b0b3e39d413c838d0d560fb414e807700e6223441d82df1c1e0b0c713429d87da0e3435580c10c0219e41b681a5073a0ea42fb91df0052166c73a859f04f219dc2cc86710cd60e7c11c851f2932148414e82d30c8a3ab474c97b30aa615ac1d08cf2853b17dc2f7864b053a023c7b68fef0202109a1f6c0c10c0219e41b681a5073a17dc2cd8e750b3e09e428f86770b3a079c918924c871b0e341f64427a462082a1c6c0c106da17dc8ef80291cea166c10985c30ab2249a1b6c0c106da0e3437883fd94ae00a21c6c38d07db3ac4060438d86da084c43c855110e50db6aab836c870f05b408992b486db0304014851f0cee166c2ce842b0a12056c2ac921a862f030433b97a3018e19ac28f8213062e3a5c23a8ea71aa63a64a9d8d3a862f4d8c06042138a3e0304a4c85f70bfe17bc335922f08ea1922084ce5310ae078409440c18182310c06097b10182555c08494210362147c70992412c4e17cc2fd8212834334c467f410982120684512810901820e9c5e383170d060db448388f7260625fa1b6c3fd01810c5e0848a470343030493581bb070d03060d083a32aae04240608a3902120304b618a488183068408480c105a609cc10c839f062e33246618cc717122f7434283b306be3dcc365431783420304084839f04e60b4c1b6831717322fb490b862d19250c5e1b681a102120e7c139850b098a0e3434193350abe21343f4879309be0fd49558316876f1a741d982e30bb90c5e5e88a9b16fe0c5c64e438d898a03041b681a102120e7c10c928904e60b4c5fd8ba30d3a0ecc1af921707b2178cbac87b686db04240d0821919e2131410c82730212142c6828bfd15921a0c9a5884d0fd21e4c26f83f5255633fc1cf8ba5062f09249c4426f9992330c6138cc7198a189c9c78aa683430424aab851f034209bc32e8a4884df068449481d30182077c28f868d0dee3a5caab820b02b60eda0d0c1a10212555cb6341a18212555c060826f1992330c6138cc7075e2a9c3d386250c4e0684662426f81820424aab83170c76067c0d0c5210a3e429c42a92630b962b347b6926f084e0e340d081a3079209bc01b419f833e06cc1d7923b0d064c0c99a8847227e475c6768c9f06da2fe21c6c5210a3e429c9318acd1fc10c5e0609557071a0424aab831712fe25942af8930862f487c060851f074e1a4474b84751d4e10b4042810307da0c5cb4c912f1e0640cc69b8f4487db18749f38646871b077c28f83a70d223a5c33141b3a4b630ca0cfcc3f19e234146818ca315920a9430a96b5269504260cf83a30211067e0cf81b284271a94bb7419f821206c428f97b1033e084c92043878a3e5b8c8ee97b10427384c2f985fb2c4e1a9424041b3aaae) (q (ReplayFast.packedGroup 6 0x2f404f949d03de0c748d28d61018e375c74c8daf2e4234ea04fd2930dee373c05e8679018e0fd42ff85ef092a19dc04f40bd821202f46eb41099d2a0054a5c8dcf018e01042cc80a5017a52747528df51d5a05e414485a312e255aa05ec1e3002b02f46eb80bd02120054706815903e60b6c00a8109017a38340ac89930a0a033474585b282b324a417480a503520e9c06380410b36167c181837706de51e470a87210a0a36040668e8b0e261cdc0638ea51ae650246cb40bd817a173c3228014817b02f408481d1018e0fd42cc82db02b102f62e786f70179252670c80c70b3234ac6f58acb1cd102f62e780150c8a373c00a810903a60b6c0e88e19014a02f42cf859d0a9a350c0d540bd88de031c72f8d671a5637ac73484db0179173e4ae8109821207b40848eb1002a19146eb81090b3e286c05280c707ea16647528d731b5e389c756843f09b6043c6d997b312925cf2084c1090b6e042433586d50d59042600a8dcf0b9e07a424581088b9f00542e781e71a4600547068dcf018e356c084846f1a72374c6cd8df71bb6347421f95451b7225e269cc46f018e0fd4a728d771b7215a46d68d3904b237bc6a24d5b814a36ec0758d1c9a8701e403984be9a473cec75581e91a461b546bc4d23802a373c084867725e2555caa885e0821319dc33c809f8cd659f42a640159b9e031c1fa8e95002a3994a4e8d2320f2031c2cc8109013e042c6ca8ea49a473cec00ad4b31a46350c0e880149a87074c691d4b31af64a8c74a8e0d018e0104bdd81e71c12356c4bd8d230e4247b21c5cd43128106a61c581a892bb074c7364941818e166448c894107fe2572867c1e11cc53dc618e80249e33082c43a4ec18202030a755c1e71af53a2e74580c69b9f1bf494940159d2a031c72f8e591a5600546b34d959ee235ca2d9c185018e0fd47348d671bd6362438882890b6535e60638d791d5535ee0638e5f1ace52b46d14d619b2a35ea6adce95018e374c6e78d611ab53a56063843d087e3a520d4c39f035201dc03a8378871719e40d4838b1e313836a6594d29c13031c0528ec11ba6373c6b0c0151a39348e0638d231c1a382400a8d60a0f3031c7528e991ae6005469d4df7818e0fd48e04d7b9ba605bc6bd4d81809e01346c04db3a96a0a341428db329be37da6dec4472b1536166c28dbd02da35ea6c2c16b02ee36127d2cfa5162e0eb46094d53a6aa432a13cc5f5047609e25ddcbbb20f10d5e6a98356a17f112c857c48b29013a2e21a843f1d1542868dd92b304aa00d4206509b8c3a5a4a838d6ad192d40ae28186aca00f401c815505b85062192252c0e50949415e06c85f8a097146c999502f8d1a1b6400d86b0a05b416c85082b51ded19362fa864c84f3446c13c4eb7851e3ada804c28f0512412a7b4c85524fd3b569148fa9167e157c5a649cf9daa05dc4e74ed5a01205cc7b44bf19daa2fc427250138ada4032803c2c1205d3ff683d909105863ca2496d01326f52296452892c8a0719b42814f9989464dc27a4cf992262136c88b4f3b818e35cc6d794ad1d493c2e785849d09463cea5e8c5671ff924b64968bd102de3d227afcf5f205a44ac22091109ce739cc13c4f5f8886415a5b2cb651ebe401c0b981771ecd415e21e844522294156141828d20e140b621f8447222512b622184ad244640b2826c5210a3e023a81dd03b1ec205d480a4f1d809e012c78e503b82f205c47c446499da219247fc502f858a3c722d3c3af0b4d40b62218516a02715a42b39012a05751d47914083810a020a814c17f283140160ba8f4a8f3f1a84315879e9fc30ed41d98ad29fbb0a9435e96249f9b168c2ea4ded9bda4f8a7dfc3bf1a6d3ed630c86469eff06ec70e4f7d89d213cc7dc4d6b987235ac5fa4f75968a33e41318bf49e9b4aac2724b35966a15742af8b1a9e5f0ed4b6791a71d993c1e2c9862b1d413b6e12f85c69d8b164c171826306be0ec4ac94ec3876a0ecc576479f84c60ec4171835f0f3d34ce3518d329d5f0ec431593169d47185474ec2d705420ae2748c6152621125e25b861d092d39d640f9345151138e60dd8e131c71396e31782d71d9a592415c4e5387662eba36bc61b0df61b5a707c3af172520b62c8882c9be32ee492548458d2221126f3c2ef0659379692492851a15180e1088603041d256e7438842908b170c358483f830250622d3c3b50b4d088e26182228bbf1fcc28b437fab3a0ebc2ef883f23560dfa111c6bd05ca1a2c9bb41918dfa09b4a1d8e37108a0dcc0a7822312b606426ecc62d1095373687184ed1f69371e8b483ad2cde5c1a6b5d0cf168934fe2c88d3e86ff0dfcb11438187760e026b1c35f1079354eaf1835a9a830ea469bc1bb28ce3a72333d0f309da3eea1a0c2e70cce0d02690c87f0d96185427243438d060d0a5d0c6850d022e82676c68f0d65332e6358490995b0d7c17183b12bf9328643f8cfe993f083c198820a993b23a486e41b58cee06d21c0d6cf22a20e0264bc46529e50bf615682fd047d325676d847720a906d633c81b52cf9320601a952c98d717cc2fd864698331a443574bed8cda1aba5bfcb7f21212f46452892d1ecd2eee140828b20e92eae6ec80e11e2d194618183a6848b026c0738651048a12aca8749e1818e0fd490849b993c226ec1d589b8973300f401d8ec497170a2c14690be951f) (ReplayFast.packedGroup 6 0xf3c4c882798d5a21543378279263526462a38b770abe26444c997a7137d2dde37e858b097615045acd44f168349fca3d84cc951b18543098a8c95e7597c7ba908495b358349644acb8abe2c2a52ecb11168229746988ad8952319bc3564a518c261a0c1538d1a94372cacbab8cb0942b2f6c4878c2493c305c4ab549d795465e9c59449d397c62ccc5288b8c899b1334225945f22ae49fa4e7c68513a51be670386f8935f173477549938abe280a4c8c55f134926367be8dcc9317227450a49858abe287200ac015205120fe00a883e92f700544eb4319802a0c621f6c01507d909be00a826e911b00544464979802a51b24bac015135d1ee600a87b88cc7005433143fd802a0ff24b8c01520bd257600a9530929f00547594949802a50622f8c0150be121ae00a886a928300547a848c9802a2322438c01510e1233600a88cc91db00549e048e7802a2f1a470c0152c4d234e00a974c91130054b7d47a7802a39fa056c01501591c8600a91888df300544ba40a3802a028a093c015024d1bae00a95748643005419046d5802a2222191c015064519f600a914e8cf30054a3f4677802a505a338c0152679035600a80d48cd700548ca4609802a1822300c0150cf917fe30a8613152517de1da96bc8bdf28546ec89f68baf0f8c20f45d18bea17f432345cf805e00d423488428b673a04b3e459f8c5a51122cec90f2ebd166eb6c944515e51666b04884e8ae728d42ae8a3e88cf119c52a4515999a2ab49ad8b3288e3184c35b8ddd19f233dc5cf8ac1168a3dd41248d1910fe18ac150903908e24742282c6850d022dda26ac0cd20a5126686a84a31e51125600a82f128da2602240cd35182d119e50e856114690e2e1448fcc86cb18bc797432f8d1219c218bc67b1d0109e6ba98278858f0b1c81742e981622eaa16dc0e113210b1e37c904a84eb10fc54842718afe50a20dac04b211906a6343907e830b0a546cf415980364a3a094c179008503762f98480819b00fc23340c7891e2632060c6871abd02fe1498d70817b18543d340a58d0e300a04fc10708a6388a014c09514ad005600a80291cc50056052809f002a006c05e857f2f5902f6052801b0052027c02c8055018e0fd47328d11128100a6052809f00b2015c02a80150cf216642cd81d900521aaca6d81df1fe2414413888e111ce234c26a832f058d00a60148e6c814b027c02c8055002a031c74580a5017a07547528e8d1b2e14546b940bd814a031c1fa809f0bfe17bc24c80bc814b02944a740bd80aa01641b2838a814b00540ef81d90cf2027c03b859f0b32095c03a8055018e461c1998e5f1ace2d646c4409f817a029433580c1013e191423a409f817e00540ec809f0b3e19e47f8859903ba096c4a440c1929e02fe04f81a9002a02942bc85f70cd62c4c0ec81dd204a554437581b50bc1029605e809f002a02940c6866b0aea07744f080bf241206d42db80150aea153205fc01503ba076433c85990b3e06a47f8825b017d0296052894e817f19e47f889e1018e0fd470c8d671bd634ac69383171c69029605280bd813e398a052c0150316027c33592930af607744f080a5241206d42db854c814b00540ee809f05b6252204fc015013e063400d80a50afe0372052c09f003600540c685f70cd60294357858103b6077c0eb900b22e2089c81286eb0bc1029605e809f802a031c1fa866b013e1acc94982e903b6077c75697b30c8a16647a184e4813f00540eb92a3002a077c06383f51cca5eec2cc81db1d4a3ab474c8d3b1ae65ecc23b84db18ad00a60ef80158cf202940668505025202940668505002a0094a6d805700aa19e42cc97bb065a09c446988e1130a39a200ac0a51cc6005404f8505019a029433c81cd03c602fc1948961052e38044bd80f9209a16cc30080a50cf20e6c0668505272a030405286f1079215cc01440bf813e469406680c103c6073432280cd0a0a4e5413a8d81271a1c846c28185014a370c063804107ea530438b8723018e396469588ed1b45027e06680c10c8a033405280c707ea027c7328e46813f167428280cd014a005406383f50bfe17bc24a97bb017e07444c58da31b86359c71a8deb1cd23964804809f02b1167605285b70b9e153433c866b0cee167c2ce81ab2cf9173e37e80c08ae7169c7254129af760ca205fc0bf03a204a2282c015014a06a63558e6c804703fc01140cd802a030405286ab2f79030673680a58b36167400a801b185e06a406085050c8a1aac05281e1013e5eec06681cb0ae516ce8d28e432a4e4f622b9c0c71bae3a6472085d11a7636bc0bb847704b10296066859b0b3a005400d8c2f0a0a027cbdd80c7008206a43558dd71bea273c75680a508cd141600a81a90d560334a4141a9819a3ac200dc51b0035033633580cd0352338428286f1002a06a42b885ff0cee5b7400d85e08a0b033471641a9819a19ac35780150ae61b5406383f50bfe19dc2f781d30a7a48ba0acc5d72a0d033600a80cd0ae2114c084c01b1da5033600a80bd8d5636da04fc97b1b1d00564a78015013e072c05e8e62813f02f408481ef017a027c00a94b9030e0c748d2813f0a0a042c0668d451d1635840c28ea51bea3ab46cb8e8d0f0a1d1ca844109817a433c00a40bd802a027c0f281e329724a4c3228948813f005404f81cb1cc600540e6809f802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x169c6e48b0f075a0a9c2db955718d217bca8683a516e1169e6058b0f18ce169c631860d0042182eaab8c688b4f319c6058b0f0b4e31a48c78a8a8bdf18bc3d692010f16217c8eb82cd1a2a31922d3c9191875147632d882689334cd4628447190a61c3c4278781057241141ec4211a7a2084215fc2c304ca1cc445642118b4e0afa0dbd52d21c906a61d5965080471bf40d48471093250ec2fa802305ee06dc35a9375263506de23886fd004620c40d48499287617d428d85412ba62002011c6fd08e212642c5854103521bf423884990c9e0b4ca1d860b0c66307489c885104da215412f945524c6553c90f86c70a36148c29286e5159a008c4c2952d0d9600cc4278847027e1e043c587f903d2064c0db851d075223a4a0d82108a3b1474428888f0c0657ec316451d966a0b2cb6090ec89331bf42b8851c88e306a442a92630dfa09e42b8851b0c9e429c64091a28353151c37e85ef0a4611c446d882d093206a41df81a5041d06a637e85ef0a4611c441685250fb215c428d88db0aca15040d447d9a43e4aac040868f25c60a5c89c92e70c01126607c8e972ed61f641038dfd157906a6b4c883b2aae1b1c6f08985227221448ba81a92e761f648d2820f03a212647d2900f12163cc44c5cef51f063e3224cd1651316126462741a9a27245d46f096992aae142c1d4899105260dc41d4883b10a21b2c42687e9109e1e043ed88470d5e19bcbcb8359040e262c44786030c5a06a422d95d709ca32a47ee8c40932320ec42886cb108e1fe442687e9109e1e048ba8acd0046262c44786032d2e18b4afd84e103264bfa4c5c6c921ee242c82c90e10b4632924c2d139074d236e2f7851b113b150444e48458d22257431e47d981f23a5cbb58dfd0cde0d52238c5ef2aae146c2b886fd0fb2151c2a0882d113a21142384603962e2de463b95bf152511c60d285250a3611c41d4973b0c06598c9db9746908b4aac0408fb52c2617f401a977b2b2911c60d2917b0a4a148c28d850b1076211410596630062352cad28470908b20ec8bd93b7159a5dec14b847190a21b2c427884d108e44fc3f4885110761adc4228ddd2f7e5a5c26f847114d20ffc22d84e519524c445a9447188e231ba44ed5571001211654296cf16691f662f795570a8220b41e485250a361f64400c801289d20b62f7857110531bf432748018caa262a3ecc6032e7603e49d696628cbb48f454a4655a89e22742ae8a128c5b20ec53f8a5d0d9656b44238b731b8e2df22f7c6fd0b3f09e42c5851d897a12ec6fe86b484f3555c2a482790b3e29542a4854104f2167c67d851d0d221bf4657855b250633a228ec54904f2167c6698bad0d16150467d84c50a8e31ec94486fd195e14743ec855b19d2162cbad84a91a9a342228ec6fd175a30149a88d0b10aa1ab435a953d251e14746848d3319d1167e13c85490b3e150465f855f1905167e2a482790bde26142cf45ef84f215042a485ef17e6157c5ea45ef8b3e09e42a085490bde06943168e7d19ad18b62a4854104f2167c944855f17021a2c37e84c50d3a157c5928cd71d8a32ac35688550a3a54f435a45ef8dfa2ee4400855f0bde238c5c045ef8dfa131434e868b0cba335c3cd858b26823ae425d814104be3da22cfc2790a82151c2a48c6d193218b437e92891686335c2c5975b095233d4307882d05422afa28ac3b3076a2baa266c3af1ca50afe57a83ab161109e626686fd0a92151c1e485150bfe09e461588e313a509e62a3854904f213341e48541057e145437e92890b3e1a0c2ff86fd074e1b2c42788470fb61fe42c584a9097a12ecb658991234a29a422d95fb08fa064cb1945158dfa238c28a459f8b3e162a28ac5a7074e437215fc2bf2cbe278a15fc6fd142a169c34189e7057e5d6c8e385150b3f12f425d8844857f238c34188db057e45dc557451591b61a0c5468992899b133413c86fd0a82152494485470a2a17bc54686550d061b2c42788470fb644fc2c584a90b3e20a48ec8bc290531a0c4728bef1a9a2f3a2cfcaed0b3e2c722f7c6fd255617bc22784bd132119567618a8d18a62f6c5528c7d16561a7422c88e50caa452228aca8d18de33045608c9b26961164427878b17ea597c5a288290c623b3468a8cf8899b1bf42a38515099a12a425e84bb132229443418a91159618bc1da855f150e2ef434e96bc9523157c8ea884f0fb655641ff84e52f4e2c82528c84510a229445868bbf15125e045b74a518abe2c644728bca8a2b09e437e85410a924a242a38515099a12f425d899109521a0c2ff81a514d229441d4820f279a0abc548839c94d317fc5498c77189e2c5c22f935b2305294622d8a5123aa213c3ed878b2ab20ffc5a98ca905ae0a843189311059a097c42a8ddc94a313945508d4d0fb6213c8ea45ef9f6a193c2fe935f0d6a5dec04189908a2b1bf462e8c8508b6133425e84bb132233349768515109d133637e858a84f3150413c84cd0bdd279e6068bb511ca2bfa4f1cc6f19822fd461c8a51168917be52085ef0d3a279a4c9ca7f14ba4894ad682bf14d126469558081081a1ad401a85c3151d133613c8541099a157c4f1890f13e1133637e858b09762d6490f86ad24c6215435a8295234621c401a8503085109e64c886fd0a820f3c13c83cf0dfa162c25d8d8315e6262c93f84cd030258341c749918dfa) (ReplayFast.packedGroup 6 0x5ac19e82650ec61ddc3848749088e1104a6790b72152190c7bd404784f6021404680891bbe0a648249075045600fc9f090031dd6428c50b8f2504023f4c023817902e242dc7bd8117145e1c8c3b9826504ce0ccc4308eba945f3baca648da9144b079485c404784f6021404680891bbe0a648249075045600fc9f090032146285c79282011fa603a485d814b008e1d6c391821b112a15a42b5846f216e5cdc8584047809e1dcc38b93dd04ca099c22390ab066616e402390b6942f03a483a804f2176024c164951d0e5a1dcca0e826706660cf42dc8ebb1f5e011c85b81792e4528567bd843308a6113c22590b72152409c855817507c6129c274841b27661f3a503c6b1228a40da4f3cec32cbd274e27d8322829742e40a589afa7be400a45dc28f10c9052e0a58fd303a6427a0a5c14b1ef612ce0f2909e8297151c45d814b132215242b284b328f922ee07480e31dd613d69bf8f24896712cc77581e7213d12ce10d87570e9a043c181812b032608540588095135e07a20a5c54902963ebc2b284b304023f4c27a8f7b02e2043c45d81e71dd603a404a947d04360c0c76749af83320dec1d348bb82963ebc2598761840e26c227ac14b1f5e12cc10384f183ca26c2259c21502963ebc02a84b309e2079427a90b10ae2083c13c834d252d13d6254864e89e33c942598fd301c608542b28f7b117605c410d87570e524dc427884a3216113c60a58faf00aa15c413c9027094e056c4e944b382963ebc0e98203136111e60b891f082974f8485c814b216215c485b84ed200605ac2b284731ef6043489687410eae086c03387e088e707340f189af1fa5052e0a590b903c63bac0a593e1200603c40b590b90aca086c3ac921308f2551c05d90a908de553c85588bf08e511e685c809508e707347e9414ba7c2400c07890b902d615947178e2b1ef604340a58eeb043653c43ab87590eba1ca43a092130e6e1f8ca5194cf11f6130c19986a305c61a2c38e87610fce11cc792805304f2142c26f843d08ee12ca239d523115a54d4049847308f24c4405c414b9ef604349f0900301e215947178e2b140e42dc50a95ab28fa1d5caa088bf29fe53c439484f109ea42ac171868b089a1c743f384df029609ec1b0908f031e35444f34a15942a42e2503d3e1200642e42b28a07142b07447e94a078a163dec08680f12a8253c427384ef13a6409a4f3cf991e49278e27392e093a74b8485545a58b4a1d5a4dec0f101c642c47f78f2493270a24141904920ea0d2c95649919c6205e40bb816b02e242dc8478faf1ef619a698c81172b9a0d2433484fb0c0126160e890b88ddf4a5c43189b08d2f3d4c7cc451b9dae15a478043058c361bbcb7b42cd860a146c2cf82cc8bb71fa442686ca8b3f1864040868f092e1bf490f92910bb6420c97342cdaaae0cac24b859f059a19562ad8c4e8b3f555c341832b0dfa184c8ea884f109a1f6c2cf8ce30ab632a22cfc7e908b613141ff9533190d146eaab830506561952182d5570d061adc19584970dfa487c66c969718de2e7c30986cb109e213493c87e90a3633e4b0c82e10bb633dc1ff83052651146e637896f173e18cc60e8cf71a622b02195c51b0dfa1a5c28d86fd250619b4195859f0b0d1a5e35a8fff0a361bf435a818b0c9e12ec25e8ddf0bd621546fe82211681163630984e390a21b2a24bc69709c61bf425b8c6b0a8e125c8f580ff243a16340e18bed0a3614ec11088008d2f1bf434b458d8d6a3ffc2c6494580361aca48cc0670435088e04d810d0eae1d6439487410e9a1cdca74882b033223ec09c86a30445236e089833d028520c6049804b01d200ec0da956a905b3c8419d8f0c903319dc92847d984f2161a372d1e512b91b7e2518f828db3354c41546bd8d6e3a422f6c615258256cc15c45eb80aa4a1a2b7d54f1f62147c28341598bd61a3437689f90ade0e944ec89ad2d4a20bc52192d102b215145178a170ab628e22b7c6ed0add17ae37683a30adf17b436c4515ab7e206430f449b8ade126c65c855f18fd126e5128b2d0c5e126c6138cc3128a1b7c73c8e39198e2f7428a839f0d3a0d0c974449b893615beaab8cc8893715bc24d8b890c42331a24dc49b0d7a330c3ec86e50c36332455385e5054a4804ba5893f198a164c31392cd0a8a17ac62a845b1971126e661882d19921bdc24d8cc6905b1b943ecc2e51986331c9ed884722d2355c59646e585ca1af466186ed259a2cb463f8c551aae0a9c22c87ad2c5224fc66246d783ca0cb2316c1bb1bd9182e42a94772ac500e6433862d0c4200e449485490a8a2dd42a98b728073182c2f78b930d3600e4586462d8bde1a342ab8c0f0a921b5a305c6e107660ed47d283a3137a478457345ef859a319c15b8498859b0b3450345db8dfa4aac121928f07d6584a2d3c35f0d0a485c1ec85db25de1eda166c2cd0d8e169a166d55718d217bc5e093b5059a2dc22f7d55718d20ecc34e8b0f151618bc30596bc8933281caab8c690bde12643108c6689331b1c58785a7076a5dec178839f053e2a2c6e4861508e21262305c68318a117be30585ef0b4e17bc6338b711516454c423913f059a2f048ec8b0e859b281c5459153108e44fc427878b2ba62c3c6e4829f0bfa0ed4b6c862f01323b6c16645ef98c218b42f78c0a8c5b246436f8c5f2aae154c63445ef86f6)) (q (ReplayFast.packedGroup 6 0x3f4c85c82310cc211bc2458eeb112a218c3914231818a3c9407d82db1f5e011c85584f327460c0c183904929de0952054c2db1f5e03147928047029638c411890b11fde06240c78f7b211e13c4a67833b20ea02a441584f3215502a607d86610c3a02a2278d3e120061d043ab909f09e203a41988eea89e30b6c7d793e12b56400a118d3e120060b6c7d7816b01e208c47bd864305b63ebc1188f7b27c2400c07880c51e4a13c410290a307a6423c0c7816b029613cc855821b089a1692278c2db1f5e08c47bd93e1200603c40a58fd328fa53fc45f95412156139c2268ed306be423a118c0c51e4a4f8480184f11fa6081411844f183124f8480182db1f5e05ac0a584f11dd617348cb84e708ee2d5485444f185b63ebc0628f2527c2400c02380f51aa23d0422890ab215213cc7bb93f522e50b6e0628f2527c2081c16d8f7b217213c4801456389d204a216dd3e12006052c09582db01e203a48588eeb04b2158c85b90270ad2126a2b1d3e12006011c0c189bc85b70b6c0628f2527c2400c0b88207008e086c1c785690ad6060485b8fef21610b6e9f0900302e204ac0628f2504023f4c3ac875b0e6e1fcc9dc82db216e409c2b490b9129642acaa7846f091e465c77542db818a3c9410093e12006484c023814b03063fbc85882db0036149c2288d7d0663079c85c42dba7c2400c06287611e4903160628fd300f6427a118c1cb136108ae4158f7a84474f542b140c5a7c21a840628223022e38c48d28691217207940f18eeb0456569c18a92051b5219e444582da8457088c85c81e527c24a5a062c193018a4f841074223a7c2400c7bd8171021e233c1118faf1ef6043c9f0900302e208ac0718047029658e4181823126e2262439483310eae4a5c10d84790ad242c485b8a1503061b0600d852684634f848018f7b02e2088c7d780e3029608c410d8479094e15a485890ab216e112c3604989a7c2011c851838f0592060483a834f06f108c67bd93e1200605c40c99639018a08c49f0809b1ef6043c3ab874d0336117c1158199054e1d6490986312006052c7178e2b08f2129c85890ab217242fc77588952992185c8d9942c84473dec9f090030326038c0628e2b028208241d489890eae1d04111867293133dec08793e1200605c404d80e30436218c39687510196231e2a8819a90c74f848018f7b02e2052c39c8745277258e48b986730a1a0c0c1af84e7066642dc847880f831e0c2c293422ba7c208ac350c193018a082a115c79104564f8480189890e5a1ce47bd81712c720c0c350838f0e930604a9f46a1a7c2400c4c48f7b02e21cb439c9639060608ac0238331211e541c82486952339099621c8128845f0cec339422ba7c2400c04d8989045e41d413290490e5a1dcc13e822b04ce1a843a48791944a427a3a4c72b0e9e1cb439c93e1200638bc7158f7b02e2043c9dc96392a0e06640cd84c52eb20eacb074265a7c2400c4c4872b0e9e1cb439c809b048209947bd8171021e4ee4b1c819905ca1a2c1af83ab07b21e44184426584ca0c9484f4265866646947d7833b211e061c4b3422fa0ea4f8480189890e5a1dcc3a283fb209219cc7d7822f0026043c1328f7b17760c7c8d2422fa7c2064c062822f04630ea4107422fa7c2400c4c4872d0e8a19cc7d7877320ea0fec82490a30e922eec827822f0462427c9f0900313121cac3a792130136066485c837d03ce1eb47758781112a5ddca64474983020d34407909e8ce705ac9b94643a47e44b227ac07b252d011e023814b27de100600d909e821311bc245848f03c642c485490271ef603c48528400808f22040448085011a423c6ef829920ea42ec9f09003008e042432190b10ce642ac27a846f2172123c8548e9f07c6100c3e087cd2a2e52dc8f744f5a162042414c9049010a02340448ddf20ea42e413d81d11fa613d40b881e31ef513d6078803f009e1c24394951b09e919ce847804702120a64824803f010a02340448ddf20ea013c9f090030c8642c4078827b0ce615acab54673810a01dc046816b02f205c47d790b71ef6045c6fe88608c87011c046814b215e42e212cc14b22bd042685d814b088a1104858915f2151011e84793e120063bac0748299209200fc042808d0112377c83a804f217609ec0a490b7008e110421d90a921560f9c14c808d0d5254da023c27b211e42ec042808d0112377c83a804f0532412401f93e120063bac0748149216e011c08483a902964684389873b0ea6484c85c82591fa6080c0e68faf0ce63dea12cceeb012a53246d481e51ef6043c489908703310426801806b02d605e40b88faf216e3dec431834d040e045c7e98e4310c23c9427390ab1d7628bc25391550841011e9f090031dd603a414c9049007e021404680891bbe41d4115804f217609ec0a58e312146285c792804702123ebc1008fd3029242dc3a4825902e23dec3218e9f145e1c8c3b488c729ed1d26220843b215242ac1f384fd2a59096650b8f2501d241d4027814b0e120964ab5876308de15ac1d882692162198475d414982f2111c2b4956a8213021404680891bbe0a64824907527c2400c77590a301d242ec0b5833d021242dca80874709da0522084c08d029604244d84047a1464f848018eeb01d20a64824803f010a02340448ddf20ea08ac02790bb04f6052c71880471f5e) (q (ReplayFast.packedGroup 6 0x1d8415b899d0fd625443b0807500e60164029805500ee01e401288870dba082c4b7819325b624942a3893d094e449a3f5c76100ea01cc03b80790442221a1c7c60f071d1f9e4a8897f00b2258cbd684190a1a448a3b0d1e90ec11e4602c805511ed1d864bf88d70d4201cc03c84bf0a8625fca2d896312a25eb4903474591a20ebc45c46ef85423c1a350c6a100b2014c4858695aaae24f4377869512611bbeaab893d065624ac5d9855d0dba24ba36bc01b0d591a86aab86fd0dae1a84377855112fd1bbe36b855f0d411b5e35086d70dde15644b746efaf6215642aa89628daf1a8436b897f12ca5ec42b089588daf1a8402c80550dae25bc2b0958312a91b76029805504425c9a36bc05900a6150478546a18d421bf449846a1927a1a5634a855712551a56bd88553125d19ce30997310da5190e37693468bbb132436182428b4b07bcb8e81f28a8b1904304452b8ad242d227ac56b17a113c68fb86cc89671a44712860088e74264200c5691ff10fe636b832887d701642e78430878340840e18ef687371864948438f898a116c3f5438587461b72198c43b0b7a2ce420f411d8d224b2c63c839f13064ed43628845073e4cfc362888d023a4b2c2fa82af2bde0fac93e42cf81fa089a0e5c6f70b6e186c94785af22d6006c1b9852682b3072c4fc82cf0b6e24a449f83a50a96151452289d9135a126c0ac8a0b14720b9434582a5128e2922167d557059d0ba6a979139078d0b3e0e585dc84cb0b5c15085ec8397555c24d8867148e072c34182e9059e282c30991d5108e44fc4268793109e1e04524833105ee0e5c1cd89c507520a7c4d6826506c70b5c238433194924c9c13242cf9492219c0e58a4710fa27143178e1f1472126c34186b9059e0ed44d693352d7a0b5c150961d109e14ac32d97010bd90b3e43381cb148e21f470f8a3908de126c52489c50c5e1a0c1da89ad0ff6157c16b82a12c3a1e1c16742e9949206c4b6241cb948e126c341839f135a072c524934b109e213442387810f2644fc132c9ad13b209940408a432b7e2712132c9d9048251dc9c4885513d20264b6c89c4839726b41cf89d9148e126c341934b109a1e4c1e089e905c60d7c9c4894d048202045214147823e4bf202bc67906b5009e08b89d302c10096798802503be3d12012cf31004a3c9c78b81cb004e3dc4784402780aa3c34086803d02d6009c1998143028e1d1a013c03d004a3c9c02c8f3d00ae3c8402a8f0d00ea01dc1bc830311f6009c39d425588de522a0e5c0ef1566011a0a3c0551e1a05a402c8f3d00ae3c84013d05b1e8d009602b80551e1a20b41988025004e051c7844027804e3afc01d80591e7a095417481cb08763d1a0e5c33100ae01547908f0d02da09940898f0f03963cc212ac1d91e89009e0f08f30804b0c0c0138077004a3c2418382551e350cc602c8f3d00aa13cc7864147a6ae051a132c281067623ca12cc01b22e108c618f9476829701440664109809e4b12067d48703d1011e85c8047135d01ee07e969c808f427c023807b1fa503161c280ce808f427c198879106c63bac04a8193018a42dc02389911ef6043c1c78faf0212052c2198453216235f4a8887230e3e1d143a6814304b206620a5c0c5216e052c1328ed28213423c7bd810f1dd602540238991046200ec1c78faf02120d8c85484012a8a0fe4239875103360ffc0a582652556290c2a78a3088e7013408787390e8a1c5c48983610285100639184010e8a19ca1c7cf7b06c6064c06290b7042a011c0a58e31030611cc847838f0462064c06290b708a6113485890bb215635f48be872288e7060c35486e511a613ec47643639dd6064c06290b7042a011c0a58e3108a20d8c7d7818305b60e3e293801b03d10d8e08980c5216e11441fa82310212011c4c8814b04ca3b4c5aa908f1ef60f4c1b1838f02861004aa2846f0d2a5a62200cec70e450e3e08980950e861d043a787570336153c10d4363822602540a293a127461d0c262868b24261d3c26f94c903325b6c3f34265818a100485b4109808e042485c84b304c90b6eae69319234a13ec4464265808e26447bd810f277253c4467856b1e4a036c858425986c60eac84790a3132642ea118c0e91dd6011c0718d0d1e4908aea0a9370818b011c06284e709da3ebcae684e9215615a4285821504623bac1158fd3227613d2118c569008e264406284e709d242ac118821b0eb21cdc2768faf2b9a3dec28589851fa64ee48139199217108c602380f101c642c454d8f24818b15a402380c5215610e4094810981d2038c77593991e4903162b480472172264410a80a9018a3ebc0848fd303a61bba084c4b31ef6142c087822b1dd6042403380f129fa42c412c90268213142c259822b1dd63dec087812929e201b481381092a9d08ae7bd810f008e2644074919729e211bcaa79026818b11cc11540a98e961d043f287571232145a023c14b27c2400c0628f2505b63ebc02390b701523bac0748231216242e42b484ed04ca198424390a9087e04a2132c047216e0b6c7d784ed27c2400c2b480a91dd603a413290aa8463011c85b844327c2400c2b680a91dd603a416d8faf09da04a2054c0c5296e3c92023d3e1200602a4023856b2161011e05493e1018a3c940238fef0312063c847838f1ef60b6c7d780c51e4a4f84801814b040a) (ReplayFast.packedGroup 6 0xaceafd82a5033108b63fc95fb08b61aec11642a381da00ec3f18725096202e4250849d104e0f941518706812f16842c886bb16f22e3422d860f15ca13143ff8565012e304489e8953061e03b4406881308861fe43f695fb190e256404a810f2c721cd439d874d0fc61c9405c84b1045b12840cc82a5104d025e5bc87ff171a025c2d08ae5109e277c8ea838f1759025e5c6860f07fe116c93c87db265211ec9a4828901da11142ed809705664efc11645db971a0ffc30787db2692116c23d80ed095215942d08ae511d623bc2c88ea10c4a128493b8647175a176c4acc4c507fe321c0ba84de8c8f1bec30d8646845b08b4159824a8fff2e942a88b82871f2e342a486fd0442161c2c4850b09520e3a3d7c2a505ca0ffc3498877102220341e896da8a5b131415282e507061ebc3ff852c92ab1a746b1495189925bb4012467395f6255457e8951160226ecaab8b090ce62c1ca55855315fd19ceaab8b0912aa2bf457c867315ee516c2af8afe8ce72544580867307ea0ffc9558b0292ab254458095570aae2c224a8d55706562bf457c85611611251e5e285591779250e343924f09bd00e601c8c74927b154c2af8c4a92771a444ae49358cd604fa41ac17f284d20ce0d38ff28787069c41a42c7aaae0f0c5868c5d058e20cc62c492b873e221a419c62b0d320ed462d91bd10b21c2c40f8a88858f2c3462e83c318b21a6437b861b106617bc163835d107a2a22419c4e70071179634882f10cbe5dea1e1c3c32aae31721e1ca890bca2c341e18c0910aa097c41985ef04e62812419c69b06c9179642a825f177e1a74544836516190f0e49f8b0d18b600843068c570d1e0f0c4888c5887870ebc31391d70786316c31a8a88878721643d4862116de543458643a5854a17b2132c3a504ca0f0c6604265874a09942f28b87197e3094a978879075232ec30695ad165517961d28cbf04ca3094378887919761a04552965517b60f1417443c3997e2a94132893b18490e961328c252aae33041d783c3074a2e1c552942d2402217c8eb893f19790f0e2f28aa504ca309430a892b10661bc41e1492b8c2a0994612887f197621e4419c92b198117962db8cbe878716dc65f887919761a041328c25128620ccb2a8b8722722f6a132c3c30b6e2a9465f82650bca2cac16b82f10c2a0a841e18cc1076a24c6238881e84cb2e1c4988cbf0d0a09945954931848209240408cba8bcb5a5451143c396560f0c660862f07460e7c65f8b87154a0b5c90b8bdb0bca288a1e1d52f0786288a497c6590ca650c2314c6850c5117968a98847227e45a42f28c2504e6286a495c021165503562fe85f501f60352492c18311a1246e00d85f1830617c2321c5b70036190a259c66b2d1d009601284b2823b009408e47d9804a1f62316c0250c591be601286f884f3009413c4023804a008a2d9c0250b65173e01285ce923300944b9409f804a027a484c0252099240e0128f7e91ef00944ad48f3804a38e20c8c0250321163e012858e8b8700942e14509804a1422246c02509190c5e012831691bb009475340c7804a031a055c0250155235e01288dc91a300946b64475804a11d2467c0251f01230e0128f6c91730094bbc4899804a3ce244bc0251e21222e0128ee8910f0094771487d804a3ad243cc025187521d60128ea890e70094b8a4869804a3a4a17dc02505f5218e0128e86908b00947424843804a3a0a416c0251cf920960128e7a8ff7009472847eb804a391217ac02505e91f9e0128e3c8f23009471d4761804a38da3a2c0251c451cf60128e208dbb009470e41ab804a06aa350c0251c251a560128e108cbf009470245eb804a37f227ac0251bf50f060128df287030094412408f804a210a01bc025006d01de012808e80eb15ac85640738ad2440202cd1030ad6408202ac3ad07562ba2029c4f51ff5009603b807300ea0094029822110e9014e02980551e31009602986a100e60e0401280770aca01d402c80550a0e15fc2b88fe9206635747e143818afa17aa03bc0770ac21a521bfcec103d501ce039837e80f3472449440738d4201cc03c8253097d0dfe03a837f00e61a8403c959b097d0dfe03a80770dc2014c02a92810e7a3b5410582152216298444c40c59252074c2db40758d4201d4039805900aa031410a81c1038e0dfc1c081f904e2089c28385830f2221d21c0c05900a601541e08f911f7a43fc79b809301c204340b484f3094e4e0c065437f80ee21a40d286e1076a1d12062c077018a21a406280770dc20dfc43c81b10cbe0f341c0465f8d4201cc03c85410a8612fa1c0c05900a643fc79b84a710e50dfe06280770abe21ca062c077034e069406289090abe240a062d5db034e064c06281d30b6e01dc350805900aa0e041bf85710a0e157436e4381875225a446183810ca6197c96f40c580ee031449487e706fe1d844b247e79252480442980770d4212dc3f38969268a246a3f3c55f0fcd1d862ac892e818b576c1d48761018a01dc2af855312610dfe1bf855312ed1d864118898818b15943b0807700a6015401290331f86038c2af816b04361d5c39480c527951f9e1bf89348ec301dc350805900aa15f4283855d1046225a36ec37f12bd01de03b86fd0d421b743b0897f00e601e449e84bf11ae5ec42a187e68ec3016493189968dbb1bc403bc7610dea)))) (q (q (ReplayFast.packedGroup 6 0x39549d584231cae129c6a393991e2607a21b3c3330b2e164c1548dff04d21de43e1859506ce139c0ad84fd1caa4eac2118e57094e036c6a343678666165c2c982a91bfe09a43b8804f00d2359401e8595132a368408787030122026ca078d4685530d3c1a98e331c920aa46e08367132a36840c185950b260f4470b8e6b02060a4c2c08f4111a2344c72a8e5722da351a1b3c2a91b820d4c724834f1c6601a46b2803d00b616542c984e702b613f472a805106ce393c21a841f0f9a1c2406f8e610aea5a721b3c451067e0f4470b433f85260f02159c4fd1caa014402d82470876561a154c3531c920d3c135c3d31c65096e07880ef1cae385c14988d0848f16542c984e709fa395421d841e82cf0a0c733406980d2059c1518dc080d301a40bdce33051e399a0b3d1a500d238cc19985970b26059c3b182691bfe0d4c0b6c3d31c91059e0348d251c66060c02d875707ae385c14b88d1028f395c035c0f1239501a61a6834f27b2469202dc5970b2601a402d8dc102e205dc0b58d651c66361c0358333069e46946ff93a9055101ae02d8dc102d6361c0b88d6502ee38cc0bc8e5d02ce343c013405b84d6016c0318d8702d207046b2406383ea051a02dc26b00c601ac2ca8da100b638cc0bd817302da39746b28d872632390c0fd84e709fa351c72a8061894e08aa02dcda1054635940b48d8702ea3974087806100b601a42cb8595056634a407e833f10361d8c37f809b1a8e07ec123825b1bfd0cfe733806b00d20ce62c985910ba90ace6d082a31aca399c087806100b601ac03485970b2a164c2c880950e0620742ea42a98b2e1644159426b84d639740ba82a885670c0c18f82b284d709ac6c3816905510cbe04a830f83aa34a2186c1c11b410ace1268de884d70ccc03180690b2e164c13581f503fa07ec6d08e491a8e026c1598dff04d21cc4a8e42b3869e38cc0b982a99aca0a8e0ec8e6084d70ccc030805b00d2165c2ca85930546351c135810b023e045c6d08d65013605cc3818e330ee20d3c1348dfe84d70ccc03580691a1e165c2ca859328a6502c27384fb1caa223420f87d50eee09a413542a380d601a468785950b2603dc6c694532816139c27d8e55111a107c3ea877704b609ae6ff834f1c6646940b98d6484b7165c2c982690666035c0159250848f0d3ca0897a884675d54868422d84823a8a05bc0b71999065e1b3821707b506560dd86a0827735048de412fa6d60932096c1131585017602e8497023301741298119025a2e0c6579153154104b608c887f0aa2341208cc1191a0a154465741198546213c2c8811908be154435e8b4c8233213c3c08b832b7e2c9a05bc5a1012e02dc6158b8d0d1218341728b33075a5c4205bc2471719025e09d8cd280bb017404b86890b42164435d8119111e131405b8923123e2a4c609861104920b94152825b032e4a34bb082bd051a04b411680bb025e1c8c18689170ee61e543c7819524f245a438e85a9285a0fdc382871b067e0b04135419785ca0924344877f0f021e4c427830906ba454c63d86f722d504b615282e50492184426286890e2e1c243918763055204b415982bd0efe1dec3e587930cae45a41848383285a065c19c82d104d616a411983f70dfd09ae2dd826a856708b405d42a9854a0b9412486110d12245c45081970175096e26284470882250a116c09508c214b205bc5a10232223c262805d012e1a2422d860f07fe096c2b2822d049234c43498b05014a204c01d80b70a161f743f6847b12b20aa425482b28553311c4cd82e5065e2044275918a845b168408c888f07fe183c22d805d012e1a2445388ab055208b456842a98232025c2d0888f056e096e12d82a395921544550425b8c1e092406087af187d046608c825b10ce31ea12dca93012e16848a9884f0f02180a08cc0970232091e556886719a6454c42787812b7e2cca08cc05d012e046445388ab048e219c568424787fe183c22d8689045b1b2c96d884f109a49e43ed87e9265211fcaac8959048e025422280ed24bd04661ff860f08b6025c34485a11a62092434980c10ffa2c144098815032602c43ee87ed0f061e6423d8c872b7e4e240958b570746500c0f8825b0a9232545fe950b0cc5017604b805d045a334c08c8aac845b01742d0813b90ce223a02ec22d00ba025c294813b059a31ea09dc61b0df60e14549813b182508b602e84af18e901e637b89290b6e01e40f28f6a80bb131404b86890b221aec22d83ff0c1e304489e8953061e203440984430ace1fe43f695fb190e256404a812d00ba25f415187f50ea6145c27597cf0331017604b913d10261fb4643812d182220343fc95fb012a0ffc262868912b21f2c426895308b60c3c2b384a90886142c076803b0c1e164435d805d0552454c159899b054649dc3a9822c85671bec96b42a9a27a204c3f68c11101a1fe4afd84c50d1225644a9845b061e110c076803b298e1c8c455871680bb025c89e88130fda321c0968c11101a1fe4afd809507fe13144a9845b0d120c3c2b3844301da00ec30785910d76017415187530566531c39187270fae12c4250849d0332209c1f282a90e090ace35d8591098a116c1ff860f1822025c344830f227a203440989530886159c3f687f92bf60254643812d00ba0a8c3a987cb109a12a48a9822d0566209c3128647195d) (ReplayFast.packedGroup 6 0x351c72484a7044501f6237805b0b2e165408787032dca086c0598d4726fe34a2024cdc10002393c034805b0b264c64024807d1cba53ec98484fd09ce395421a85d702b21f340f687570ae2051a03ec04900d24c646b280011c9e016c21f84db02f61dbc3d987f10e7e144c9dc84e702ca3682024c0490ad23972024c0691a1e0aa492840018002395c04480490ad63702024ce67009201a49ac80892632359401e807d1c2e000472b80f3051a0acc2b38e5c8113000472b807d1c2e164c2c880891016399c14684450ba5022673387f5009201a4044935909ce4c646b2803d00fa385c0008e5701e6016c14684450566145c72e4089809201f470b8d0f1b820f541eb8e491c6639ac46680d0809301f470b80690092018c10180d71b8101266d080011cae012472e84430ace022472a816303f6351c25195770fbd058e6d080011cae012472e8567088601f470b80f300d2016c6e08163040e351c23c84a3013635940658e430e5a139c2ef416381ae385a044c0011cae012472e85670886016c2ca958f09d21f343f78516809301f470b80691a1e060c0448dc1009236840b18d65004e0d42024c0011cae01f470b80690b2a047c7c58e0b0402218472484e71a8e395416293ab282601220b1c0891b8201f470b82470136058a123c10f0112370401e80011cae01a402d85970b2a01ac3ab86ff00a20326ab48e548113000472b807d1c2e01a42cb85950b26018c0fe81fb1b4239246a3916d058a012c04d8e5514a62184395810b022e1c0c01e8d64800301f470b8069089e000472e82671b8238a4031827b1b420e0c0fe81fb1c92351c16280e50136032439687bd0ed21dcc0448dff052a0a447198de91cce09341238e431ac90e0e031844f24a24c64019957b081a121c0f84267800239740c180691a1e0f94133807d1c2e03bc0008e5d00d2164c7358e61090e1aacb4c86a51cce2e2c8e987970565099e0008e5d09fa2412000c44f00fa385c1c18dc100021014133842303020d42211c069263201dc8a5810103d1101601e803b1aca34a40be810100ed099e733844700fa385c146800107063704077844f04ce39541f3956102a201dc07d8d4700960522133c05101de016c2ca85930e121f34274841e8113165c2c98266800301f470b83831b8202240008e6684cf099c16082c31c92081c6a3400184f6111c0008dff052a0d461eb8e32800303bc02d800102c7351c10380d787aa3922000c04f0b2e164c16182670ec61dcc384872d00020322044c27b011202141c18dc1089e01f470b80690b2e16548a5815d02c64c646d0802b021604846b28351007a38cc6ef8e671bfe111c02780d719a2351c04d86fe8707113c03e8e1700d2016c2cb859502fe38a4031810504f636841c1935925fa4c64015810b0242359401e83511c66377c7338dff088e013c06b8d4701ca026c833435184f6399c6b2802b09ce113c68785950b26111c1a8881b103a1f343b3841f049a39547308de90f4e121c83b438380d2018c6d0827b00fa385c2cb859303fa07ec7248d4701ca0b14a74872d0ee61f441338dff052a0e0c71943e582c20aa63758e6a80fb01f40b6c6451cd50276492827b052e399c1f28de880fb0aa4202807d09ce370472b8e5d0ada110c0788e5d0252370203ec09d1a8e012c0348e431aca00f41548dc11cae101472e856d01e201f4719805b27fa55fc733409d884634a41548dc100fa38cc04e898f02d9108e0348e430552395c20280b10846351c22f816503d1117e7218a58884737040348e431aca39742b68f83093e09a2202c2a91b8201f47198e5708a2399c0c180f100d2016c2cb8595051e11142028de9052e01dc56680ff1a8e34a4025803b27f2024c15986ff02160582202c28f00d200fc1598e0b1c8636846b2851104990aa603e8e3300d2164c2c882a91cba11441e0833f1cce3adc14b8dff1bd20f949848e4303fa07ec6b28e491a8e0c1c164876487cb00fc2c98591048e0acc6fc87d48553040c0bf807d1c66395c02d84430552367403b8dff04f60a5c0278e671bd20d4401f87f70f7e01bc45780e71a5213646a342a98b2a11247338e5506a2206c3e6958e80fb395c0348d0f0b2a164c0c0829b055201f469784511caa0f946e080631b4221c48b681fb1a8d0f9614d807d0866397472b856d01e2158a154ce57020603e407f8dc11a8e34a4049805b11f909a69708e5480d30aa46ff816700d2397413484471ccd09a619985970b260aa46ff82690b221de43fb83a38baa399a1c7c43f02f509362cb8591060e09321c1c3511ccd0d9e0748d2886a3164c2c8828f088e1752154c34f1c660d440348e5d0666016c2c985911cce0a3c22385d50fee1e941b48303234a359418388411bd105ee2ca859109b61012034c069055237fc1a7817a8553059c034c0691aca00f40c1833300b6165c2c982a91bfe013c13487630eae0d9c6e08383071e351c07187090866149c2b2805b2dc90e3e1c183671b820ccc2cb8593055237fc13487630eae1dc402780691aca00f40c1805b0b2a54ac6d0810f0e06025469480f5071e081c724806b1cae114c29385eb0afa23a21c7d52b1b82359401e818300b6577c01981ed2a42393c1c28e5701e210f4384438588a64f1a1c1c3670666165c2c982a91bfe09a43bc87c300d21654273815b09fa)) (q (ReplayFast.packedGroup 6 0x6340b18da102260594694803b01da025438186ff0e3e051c6a380f700ee09ec38984372a8a55dc72a41478002361c089814682cb077473041638032393c0008d8702c6139c279826882c700046c381c11aca043401e804d0b2e165441587430e06070c6948093235a351a03fc5950b262d3a03ec07d1b82395c03f8d650002361c0b181130619058e72b807d1b8201fc6b280bf02c607041978da082c700046c3804d0b2e165436887430e0600ec187414781ce006472780011b0e013402d85970b2a1c0c0978743093e051409cc9e31ca904be2cb8595257101fe000807f1b0d01f672b80f10ada01f46b280011b0e016c10d87570e8202fc41540c980b61daa05fc0191c9e00046c384e709de09a203ece570ada03c422180191c9e00046c3805b04361d5c3e680651caa553c23792e109ce55048c080c91b4101962ca859309de107a00cc5950b22006403e8e5d087e0e3c2018d6500ca01f472e80191cc20e3c6b280011b0e164c0e68da1022607646e080d71caa02fc2b282790666078c1b394fe81af54249fa80d6817f006403e8e5d071e35942ca8591087e100c2378e6103b237040008d87039a36840898041009a016c2cb8661089642fc6a384bf1a523e6c04d81070e061bfc70b872b0e261c7c48082d5115901f600c85950b2202fc72b812f1b82041403e840308de29ec730412f825e38cc3558e6a825f02fc72b83d702da385a068c4e70ad6550205fc5950b22006421e840308ee34a473080bf03ba370205fce6701e2164402083f50002361c026805b0b265524141828d051237fc70b80bf1bd102760e68da080cb395c23b80499a52078c730401980fa00646e087c10e8200046c380491cba01946b28189013a03bc078825b01a2385c72b8dff1b42027c1178e32813b01043d980011b0e013402d806f013a02ce07e8e16813b00046c3804d00b61ecc020806f04f6012472e80651aca06243e087cd11a2395c04e8d4701f23d04059409d809239740328d6503121f1439187c10f9a01040978e55013a03fc5ff8d28825f16542c9814680cb01043d980191b82012472e876f0eb21f043a087cd0002361c026805b0b2e16542c9810d0dfe0194037812f01fa351c70b80931a5203fc09c8e33013e1d1472b844d1caa051e24f841c827300046c394cf06660a1c1408de9241637fa032c0191b821ecc39f87c90eda00046c3806501de03a40788e171a52395c04f88fb1c660c0c730824d091628f46f4412f8002361c41584e7299e0ccc39f804d00b601bc07e8e17025e39246d38da1122656ac18183610aca203c719412f8002361ca678333067a37fc9568e67051237a207ec28d1ccd012600c8dc10f661cfc0008d870092359408684db2b51035e27791ce81a303a4064c1c91a51012602087c100923684044c1cd1cc101260008d87009a165c2ca81130dfe024404d80951a8e34a407a80d880331f0402080490112397426d80191ac9022603e87b30f8201040008d87009a016c2cb85950112037c08180f701fa01bc70b8d471a52059c1458285012637fc7198de90dfe08c40868d648113022472b818d00fa1f043e680410002361c04e80b39eee395204ec7b30f9200046c3804d00b6164c2c88f4104f601bc6fc8e66811306343e4807d0f7e164c2c8810508a601dc13d83a280fb110473340699bfe38cc8878de880931ecc39f80011b0e012409c8d6480931f0402080198002361c02685970b2a07540e08d291b42025408986fe800300046b282a300910006034804900c636840bf80011c9e01042cb8595021e01f40fd8d470096026c37f87030f821cac1c78e5d1cc215d400c8ed9070a113472b951b1ca900660008e4f0b2a0104034804900c63684087807d03f6351c025859701361bfc3e0838f1cba00643e1859309ce13f48e78e5480fb01a402480631b42043c0008e4f00b6164c9ac84e700fa1f3c8e78e5509fa397426d93eb071d01f6034804900c6368408780011c9e01042cb85950ede0e3c72e84fd1caa01447308703012a07746944049809201f46e080691a1e15a472e8e6b03061bac0b040498112359403e80491b82000472780690b26139c0ab856b0ad2395c72e8e6b10c2395402884350bae1f343228e171cce0a34668408980d2390c273811700fa37040008e4f0082016c68785930ad615a472b8e5d1cc2218427d8e55064646940f18051086a175c71983191a521f3404e8db101d21c2203ec04900d202cc6d082031c9201f46b28e4301a2139c0448e5480fb01240598da10402351c0008e4f00fa397421f8dc100b605ec3b787592dc902ce0008e4f00fa397421f8dc10166359426d817b27ca4ee2059c0011c9e01f472e843f009201a402d85931c86139c0648d47040e392405980d180d2390c6e08d0f234a1a4433c831504d503260348e4309ce0004727807d1cba10fc6e0804100b6343c2cb85950b22012c07191a506061a440308e5509fe19e418c83151bd238cc143812e8167145c72a87ef0f9a175a03ec18300d201f46e080011c9e032402d85950b2610d473083851cae01ac24e94d10ead01f66e080011c9e010468785950b26164427384fb09fa395402884350bae1f3c3ea87cd0ede1efc3ab84030112368403e8d651cce46941c583191bd102260008e4f086a164c2eb87bd100601246e082010406) (q (ReplayFast.packedGroup 6 0x184ae68f8d02ea00f49ac833328a6048c4ca8fdf1ce243b42c2844301ee017c798809b01ce128c065872d0e2e077413d80bf1dea21ac476834f21ba058c84040f780c2514c07b935880cb018400a90f300ca43b42b3815880cb20d4030c9951fbe005487981fb03fa3cc486e805b21ea088403090ed020a05547c6810f21e605d4099873902ca3bd403d806482ab5afc070c44f27a501ee04d872d0ea2231ca9a406581c23e34087809b00ca1cb43a894e9075a0662032d0f31f1a05d439c87f302665afc243894b00c7553c87240618ace110c07384a326e21ccc3eb84b0802b005400bc57521e9005600a8155002e055c138401782aa114c714807b00c63f7c00a84fd09ce05fc0ae81fb03fa3cc486e817b00ca3cc4082845321ca04ac030804701ca022400b4061a1ca0a6c1938d9d009251cc86090f7210216fc19a8b60802f00f4798809b04f6014406580610e5a005c38b817321820a6c14a90f7200e23fc840415580f6018c7ef801509fa439427390ed086e05540fd8f3101ce546c90680610e5643841f0921321ea077477a95552c25055600a84fd21ca43b424e843700f6018c02884fb09ce39c49288819263200cc0908f8d02aa324402380f31dce43844cc87c3007a1aa45c590c102e601ba0aad0e521da127486e86e9072e055443d415f83ba3bd20aad11d143e0ee44f8407b802a056c03d801502b6057c00a84fb09fa43940ad8ef500ce3f7c0aa8f8d02b210dc04a8e7102da06de35488ec82db00ec86080bf02e606d4a668f3082bf09c48764155802a056c73882da802b05fc4ca801502be05840fd806502ca3f7c087812b1e62026c1e28ef5043e07c492c85e103365a8c2e7875314f654b4397890b2a6900564ca8fdf02fe39c408b8f8d02ca0054984893b02aa03de07b8d8c82ab3bd40198f3102aa54d425381b682ab3bd479880e100be00c4396872b02da484c86094c7270e2a3c6d44015932a3f7c0b28ef5022e3e340bf8e7103f6055402f8f3101c205ec9b8872d02da4304354801482f7129cab490e482db00f41ae8173017e1c5c219852682cf4b84b5f4135826a4c620b2c1dd21e9058e1648691115a1cb43b983fb20b22a3c11490f7050650720a3c44d107e57dc476414383a243d209cd0590632469209ac88d234904be1e8804681fb038c798937f01e243b424590f48193406c8608177007a1c4c39b87090e82060c7dd810d11f63eec80d90c102ee0d7c0a140bfa1820a3c87b40b3a5c2439204ec44521ed022621d90f680ff0a1cab5407d83fe07dc86e8fdf067a236cb2588b28017002c87b40659f1a016e0ec90f480171f1c3e9872f0eea43b477a80ed1ce20e04081829b00164164144805b00ca43cc7c695011f76045c43581c121ba3f7c04a807d21c21124872951b1e6222c40fd839909ce1ba447c81350662420203ec7252a8d002e77a90ed070201f4005831f151e00c4ad3407d8e4a43b477a80ed070201fc22890e108ee01f203fd0e51ce20e0422a807f1f1a13e44a785ad115101fe87990ed1dea03b401d817520b6420487a807f038e3f7a03fc72f2a365dac798407daa8a01a67ef8067838e43d2005c7c701da3e34219844d089243cc87096bf02ea11dc20388830b42002ca768ff705064202032c7c701da0e04219810300b643cc0ba95010f0a22f47dd804f21ca1094840405b8866113422890e521c20f8c23b966480930a5c1e0401988a615fc76c400180fe01a472e80bf0002361c0328d65021a01f400c8e4f0aca1b443a1874b009234a4ab980c908723952024c05b0002361c0328d65021a012403e804d0b2e16543818095012636847898d4680b701fc2b280691cba00046c380bf00ca359408686d10e821d5c3a5805b0442370410d8067019101fe0008d8700ca359408680691cba02fc36887430b2a165c0008d8700ca35940868049009a1c0c00c8e4f00fa113c8af8d29012639846a384872ac901a604480651aca02746e080691a5203a403f8e550002361c02d856504361d5c27990688113019403e809d0112351c03480191c9e35240cf409d8032393c03e948b090e3982044c5950b2e00046c380651aca0434024804d00d234a404987030e861cac37f807f1caa01f402d80891056533c45684170666228c1308dff255a37a407e82871c2e027c71940898002361c0328d65021a01240268069011234a203fc0191c9e01fc03e408981c2024c09740698032393c03e957b005e01f400c955f1c9d019600c8e4f00fa113c032818900d234a424481012a3201da034c0690032393c03e8e670876395403fd5671cc101a603f80490002361c026805b01121d8c0348e1701d61c543df8e6700fe0ce2034c06503120064727807d089e00046c38593013e041c4688d9d052e01a2044c07f0b26164440d83a280ff01940c4807d04f62344059406580fa006472780011b0e397405f8e612ace395421c806503b21f0c6e0874b22e6027203ec07d009300f401d80491ac901f672b807d1b8203c400c8e4f0002361c02d85950ad601fc6b2810d04361d5c3e687411e7e04e4a51407f811236840a380951a5200046c38e570032393c730848f03c6553c6b28e5509e601fa0a3c0011b0e044c02685970b2a1c0c3ac807d1b82395c02d806a80fb0064727807d1cba114472b80011b0e013402d85970b2a) (ReplayFast.packedGroup 6 0x39c4019834f0bd61aa41b7908121ee037c0a391a5009e0a0c8728f8d087600f44f04033800e00140088015203643040bb83d7213e00cc348868f234a3e34034813729e216fc0878de31d1e3f7a019c015203611d474b88dd21da3cc477a809311f9001e0088015000e406a002c011002a406c00280078ad615a487690f521e6060c1c240058022005480d803321e6060c002917127de149c8fe843308a2114c87290e121da43dc028804101e2018c0b0809b0062224c1468283213e466c8404005806643cc00a901b00d201bcab4844d030643dc89c803f234a3e3401e817104361d643ad92130e6e01fc1f390e1088243d4ab581090ae20014003805f210243b4aa38131069e3bd42df82911aa101fe008952c80df005480d8069006643cc03090e500de43b421b807f0136086c3ae87e3096101fe872843700fd00fe1478283007d01fe00a901b00d2018e00a901b227246947c681710436018c3ad406f802a406c034803321e615c487b843b00de05c404d8f8d22724692037c03321e6004400a901b04361d6c0318e431c1603da031d0f7227246947c6803d22fa042401fd0c1069e4202019c015203605e4285801100c200fcb5f90f525c2439421c84e912961fbc3fa87cd0fc6106c1f094eb006643b201fce43004f4cc48d240119ce2009c00890e509fe00fc03196bf234a045c34883230d61018e00a901b004e43cc2b4807f093500fe00890e509fe005480d802721e615a427380611ce200fc237806321da122424381ef03e6047c1918a0680c705e407884ac807f018c008c0152036009c87981790ad2139c03084390a2e1fbc3f887cd2426266420d90e107c2004401f90ed089e103480d846f09123d3c77a403f89ce018401390f30872005480d81790ad2145c3fa87e3006703c4258402789fa439427d84e7002a406c01f80f501c615ac876803302b601a404490f708a601440c18061002a406c738806f2182009c04f8f8d008e0a3466891790e5226c406582071e6101be147805100c2005480d806f07ae1f0c84f8421020e36742de90808067005480d80f501c615ac87690f509fa439427380611ce20b6c09494fb24a23f7c01994eb21ee438421d81e907c64e6407e822b1e6104a673884fb0306005480d80f501c615ac87684530252430416d84fd21ca223487b83d7213e24940838d9d28e60a5c84085bf0b7a276a094c6a911da206207ac015203639c40bb8171013643047c6815b0cd1038e00a901b00d203d4876818300c2005480d812909fa439427d803f1fbe0e340718f30825301fc0ac8061002a406c1008f3121ea07340e8898a81eb139c27e812921c900fe738803d007e04e47c6407f802a406c03f8f8d02e203d42c584fd21ca43b42b284e7025310dc0308015203601ac3af875708de1f349dd954321c20f84b09407f81ea43b400a858b09fa439421b805109f6406c07885890aca39c408b82db064646940f1815b21820c6477a809b20b200ec03f40f58aca005480d8069026a43cc3ec817902b6054c95f84bb0ec250dc13d90e1008210fc06d805f2ad5026e0c18015203639c40bb81712182009c7c6406180c2026c07a812902c613f42b8815d21ca129c798820101ed058e00a901b025201a403080f509ce026c2b290f3257e12eca1b90e12d7e10fc8ae415d80c204a407a809b09fa15c487284a71e624e6478981f0825303d404d801521da162c24e84fd21c903d604d801501ea0574aef8129006643b4a96849d21c9057644e85868253018400a80f50136544c2b881ec81eb026c00a80f504023cc425184a721da4394225842f025204d62b890f482531f640a7826d0ec103d604d8565002a406c0308f8d1fbe043c07a806929e203dc2b896bf03d2151c970937f21ca129c79840f7802a07b207ac015013639c4876858b093a128c8728f312a5a55a410383ef21ba06dc474409b80c23e3400a901b013604a407b8fdf03d207b4087813521da03c424e84a329e2439479892e101ea5afc9f791fc826b3e34034915f215e53c422996be81ef026c07b8203034e1ba42f041298136005480d856b0ad243b487984530ce903de04d8061002a406c0ac856b0ad243b487a90f308a642bca8981e88137005480d809b01ee43cc091c56902b103de04d84fd21ca127425390ed01b63cc204dc061002a406c0ad809b0ad615a487690f521e6114c857817b14b23cc204dc15b02a2005480d80611f1a05c401e849b013613f40bd90e51e621274876806901c73fbc10d827b0eba219487b409bad7e43d404d91450d59026e8728501093a132ca7590ec80d303a40718ef5296e3cc2032c0f1088604a2030d1a50d221ab48d2806102fa0054738806521ca127425390ed1e62081c7f78c9d06d6009a032c4fd2a5a55a41f7888c80c3005480d8e7100c215a416d90f280c339c4ae6806121da036c79884a721ca13fc09a4061ab9a0054254849d21ca13f42c58158802b016c00a806500c201a48798f8d02ea139c87684430ace145c3f8873724261fd4087963921ea53f418181dd2d7e3bd450380ed1012002ca63846f1b5250dc48e85ab0b5d019600a90f3020a026c0328fdf21ea048c0ec8f8d02aa05d4087849b02661ce407b815e8247026c41a40f783f601ec7984065813607d441a406180ca018404dc57921e90186032801521e6))))) (q (q (q (ReplayFast.packedGroup 6 0x19e30280d480cb0ed472d4063807606d2030d3351ce9017e838909a80b7242435a404187720d0201fc5fb01b900ce3628970804f342402e8cfa802f187424840118cde1aba005d0d721aa3e1486990d102ea08cc1f188d8800b3e9c83284ef20c50006005803f00020014333800b01be00040028fbb000e3e349d790f52d7e077477a80ed21da15e4070400b800243cc0028fbb000e3e340868011004e3cc400b90ed253a43d4005850d038e07747ef8ef50da21d0c3a392130e5e20242559534801700147dd80071f1a04340b48133000243cc0028fbb002e43b422180071f1a05a401e804d0e76468405f80051f7601340038f8d007a05a400090f3002e43b4221873b2342004487a929d0016011c14690f6802f00442b2800121e600147dd80071f1a199c2b4901b21ea041400b4027800243cc008856721da03ec2b4901b000a199c7dd80071f1a04340b4803d009a1b443a187470e6e00cc8d080272d7e04ca013c44f004d00ce00090f3000a3eec0038f8d021a05a42878132804f09ec05f818b00ed005e0aa93ae80230004879801721ca10e40038f8d002200147dd810d0fc1005e00090f3000e3e34008801721ea5afc0028fbb2a9e11bc243848f21da3bd4221802700663f7c02087232a4646b47984041800243cc0028fbb000e3e340b485de80670434aa2922d0da1009e0038001002e5afc87990f52a9e121c87680652035005e0028fbb000e4ebc7c64011800243cc0028fbb000e3e340868169009a139c27790e5002e04cc39d802729da0042013c0051f76001c7c6810d02d2005c099873f0fca0004879806d0a31005e00090f3000a3eec27790e509ce001c0b34001800a3eec0038f8d021a05a47378001002a159400b901b00d2009ca78821b0eae1d643a087371056533c47d84c30d160b8c1b094510f1e0c2414490f6804f005400b901b00d215940028fbb000e3e340b4803d009a55ac04e813521d9005e00b8015800a3eec0038f8d021a05a40138133002a43b40028fbb00b605642b5901b00c2001c7c687350e761d0441584f30aaa439422680410066274202dc0051f76016c7ef8027002a43b40038f8d021a05a402f901b02664ebc84a87350e7613cc394874121ca113402090c113460cec86e908103fe0cfc34b8f3080c300147dd8027002a43b40038f8d0606432c36c873b09e6439422680411831016e0038f8d000a3eec00a90ed00b6009c02f901b03ee3cc407391fb21ca11340fc90dd021a05a409990950e760cdc02090c080bf0434078856b29e1016e00a90ed02b215ac033901a804f005487680051f76001c7c68027011a10cc228844d21c2439426b84dd21ea017c41594cf09ee016c19990f721ca43840028fbb000e3e340b48e6f00020184840942b02964162030c169007a1e8439b814b260e23ea02fd0f721da00147dd80071f1a05a401e87430e8e1cdc02d905b117a22ec8409059218208d447d8303151d002e0ee800a80b703c4076815f2035009e00a90ed000a3eec0038f8d021a05a40138ed909ce05143a3804100664e8a020c0051f76001c7c68169007a01341c0804721ee03cc2228426806700147dd80071f1a05a401e804d218216fc024804701e60a2c04e91a0804f43d40138fdf2036074477a801521da00147dd80071f1a05a42b5806b02b21b7c3ab8f310e82081441594cf21ba139c19b8040804f406c00a90ed01e200147dd80d1004d00560038453002a43d40198215215e07a2020ced3218100ce87a80051f76001c7c6810d02d2406c0ee8ef50032139c0a287432426010401990dd03fe3cc412a9522808309c480d403388a604140c68077000a3eec0038f8d02d200cc04f85eb1bbe170c4b3804721024164252807d1e6100ce0028fbb000e3e348608d3d0b7e0a5c097401580ce0054273901b006601040a18ef4808311bc0028fbb000e3e340868169028a1d0c90980e92a4602ec7988091279900ce00a84e7000a3eec0038f8d021a05a40a287470e5e1d0c909901b02863bd40748033033e3cc2019c093115a02e416b9737020e427a013c5271da643dc860901b00d2001c7c680051f76013414780270192438421d80b2802b43d40e88ef5038e0054872956721c2074477a901b01d2114c1c28ed321ee009e86080071f1a00147dd804d08820a3c0644015a03603a40028fbb08a6001c7c6810d02d200f427994a30e8e3b4c86088bb21ed001e02d800680234b848704007a03600147dd80070aca15ac2b490ed21ea43cc22981cd0312149c7ef84e7270a45cc0f18f310e863bd407d9213112a11bc53d4007a036001c87a80051f7605ac02681cd1fbe078c77a803b01d2173410d88bf09ce1d6c3ae90e500221c5c0028fbb009a39c487b828f0f0a430482c867d2b4d004687b8441088a438448290ec800f001433390f3203600147dd816b015245cc7ef81cd21e9001600880051c8600cc013400580823e3400a901b006643cc0bc8007000a018402f8f312dca1c04a78405f802a0014003803300be162c24d405f8066005407d805f0b0e151c9bf959103d1017e00380050935010600a803f80d2406a019c007000a004403080152036060c01993091c86382c0b08f8d1fbe042c0b8838d29e23cc407880ef040e43b484f90dd013e23a2019c007000a00cc291849a8067001c00880152036) (ReplayFast.packedGroup 6 0x39c04d85390a12069c113409b8896113c37886fd0d561a9ca26808b011a0de40a380e701361b0c0b28645096a4aac09f81af10d207a410a81cb16fe5ae40fb83b5075a08166108555186107de339814b03ee29945718b330f5e2d4a0e5c35d07520d344c681c310765aac27141c38072456467441af8d8606bc29882fb12f1039e361808b08d211ac17d897909a214cc29780e6828f00e4045808d06f21b0c35383a711ae06c417b86710dba0d2c137823f028d02be3f585cf11ee0774057414787e213440a341b785f259120dac58711a216220bec78b04be3b320bdc0392bfd02b631d8641015905b653a955714fa05b453c832b0ac229da0b6d55714fa156453a40bf807202fa062d05321220ad477740b38cee577a04bc03914a901e62f78a870ac22a4a038c03916ae30140388d0a80eb2fac2a78bf480d30d340c088d28073237c0e18039056e310c5f340398c4201a403a80390d8e06dc04b403980d200e4433864318461a3437688792a5e0c1465983a9105e2e1203ac06900ea310c204407580d20adc24d406984a601a401c88670dee310c30d96f7125206d405985b703ca031449f807516e62da45ce8b8f1736185c1ff82a523d2006c5cf83af228e01e47f28f9308ba26aa03ac68d056e01d40b687af0dae12620b6cc4311be33dc0b68cf280eb1a3462186bf181a30d41ff824902fa4182034c86700ea154c03488df0c42017403a82b70396248203ac03900d2237c0e182b70d1a337c61681cb0dee5e2466d8937042d01a631080750aa601a446f81b7026901a60bd807500d21a2c26286bb11be219c49f81b7027a31046838edf26a21eaa03ac17b0c4200e40e182b71722219c0db8c2d0f5e336a029c0530ad201d20bdc039056e070c24c413580ba2e9a01cc039040e153c621820504464f5c0bd8135173d05ee6218623259a1bb45608cf702f630e2111c6f711be08146219789173e310c6378c4315820c0c67b886718721ebc44742078aae00e62738c43056e1a3424d86212aae081437b8867231a00e410b8207157633ac3d78c32840f1884aab82050aba081a10bcc43056e292a103cc43056e33c402e8cfe840b18840db41fda1320f5480a41f98c2e1bba0aaca3b02aa0f4c1eb909083ef313c2aa85ee83eb14bc46741eda20e15a481141d583062522094c1291e6a129c87e41cd877a48820e4c615075a0a9c40f91e3109e211c42982170f0245a438782bb057258bc6ab8edf07b20254176828703360da43d18754838b1b0c34888e70dca46420bec17d0471070e37b85b70d1a1b5a0dbc9290a9606d615b85b70dee4aac947801b27de114485041adadb219ca0cfd1e1148106361d783b50ce505fe77690c482fb51645f6417b85a22d12059c41526be02ca0b9d77b079d05b61d787b082cf0bbc1fc4165806200ac093808e82c71adc22c91d123a9007622d84c50d0600743658193109e21343ed87e908fa59d4270415f8cf60be4092884482bb401c7fe4155947642f41ea908a82a7025429488990ca2295a08fc8b7023d04de03b837908660c0c09b4069849201a20a6c2f3049d052e2ab85591635051e2358036827b555c600814717ca0cac09e8bf6828f051c2aa8bd2828f2fdc5e986f50ac2300209ec55917a504e62b585671ecd03d60b481368197032c076c377027a2602065c0ed06ea032c34886b281db032c17886910d8a03b432f869511c21804265848d0d8a06b409c86ac81db555c3b0848d0b6e032c17880f506de051ca1380ed2bd5051eaab876111e6178207ad5570ec212342db80cb130203d40828509028e23cc2a641478196599c0e6932681eb0bc419489812aae1d8424680cb00ee113cb3386b52556051ca1380f52bd5051e36288f304ae00d40168237027311b413740cb85e204e40658ff1013e4cfc3559219232636446cc4145852a0a4419440cb8d22032c3228474819704e436282f105b61a443358601028a06240a392cb035a07040e681b10196132caab83cf10e618f2065c4532bb2149c13780cb0d5d051e178818908a61a4415783910cbe051c00c8385096e3b040f741458312114c348919328de0abc37c8527097a15f456792188273051422982f1034a051c09c8101043e07a20a3c189105a149a0a2c6c50afe15c425b977b034a07bc2fa85fd07d9050e14d89388273170c7f84137809a00f467341358dda4b32099c1c5073904be37e80d10d6904a6251849d1e65047eb368a0081fb141c4c68f292e6a434a07bc1a503dd03d60e6850881ab035450740ed81da1422078c31f25b103b60d8854c81cf04fc0f840e5830e5852071c61d08a2332a039c073203a407a070c57314a903562f7855d1411034637e80d103160894aab88e301aa0dc43b0921d0c9d037621896ea81ab1bf4068818b09f2088419592c90c9e5c7c2bc85351001034637e858b097a12ec2f587d88197148c37e921f092e193c25e80cb1c05012629186fd0afe012419f838100221f9c2e8823e8197170c35488c881930adc064857500460cac2a08cd6819315d40119557065633a42a0923919f503065f6853c817f0e9c00040b3ad3e193a054c0a901ca0532054cf2301d63af204ec83b27261b3a04dc4cf07e5022634e96e080ff1b0c4a8407d84fe0afa037c6c5092901b61bd8df080831a74020406b8766169a034c60f0181)) (q (ReplayFast.packedGroup 6 0xbe601c928a85e700e493342ed80724a0216dc03925110b5601c915885a300e492342c980722ee215fc03919ad0aee01c8cfc856f00e468442b380722fca158c03917d10aa601c8b42854700e45704291807228d2145c03916750a1e01c8c1e850300e4647427f8072287213dc039170109ae01c89ca84d300e44f54267807233ba130c039147d096e01c8cd284af00e4514425580722cc2129c03917f5093e01c8ba2849b00e4680424780723412122c03917a908f601c8c04847700e461e423980723372118c03913fd08be01c8c72845700e45a54229807232aa111c0391649085e01c8b56841300e46724207807233a2102c039188d07fe01c8d0a83f700e465741f7807231ea0e5c03915a106f601c8cfa837700e41d341af80722d8a0c2c039175905d601c89dc82cb00e45ca415d807229ba0a3c039175104a601c854c824f00e4626412580722c52091c0391419048601c8c6c823700e4531411380722afa088c039156d040601c8a9e81fb00e44d940e780722b1a06ec0391499036e01c8b5081af00e465340bd80722f82057c039199d02b601c8cb4815700e41d380028153020c18584be814f3b8477e80cd1df502861028c3e813703ac92f40338072000c01983a68127441487d84db1f2101ee4b3953d047d00ce36186a700f625ec0c084c9006501ee0d8807b0de2273437e946880f701ec047c6fd02b101ee355937d06ba1bc444c83cf26ea01ec51b8555143d01ee04c883d134a15544d440639f1e15a47b1402fa9b20f2c5bf40038d4e000c031863b0c8201ec26786710d8611a43048035005e0ac2045c08b1f7205a47c4408b82de401203ed0d51dde3f5c79482451f6501ee37886fd00060dc4031807b00fa0bec7ff921d012603e464f407d8c8218ec361846b015a18240538fff193d01ee03186410c76000c04586fd0de21a9c355938700f6056403e811f011d024e36186a70d5625e447085310a1101f617b8671287a0e5c26780aa80f74e1c36183450daa2384284852f0a62182436e83cc80c701ec35586f10006022c32595b7079a018c08f90d680c71a9c37886fd0006022c32595b700f60f340ac83730d8601f416788cb126a047c7c2909121aa436c7778f2902ea1114031407d8de2192cadb811f201a15b486a4063851a024c031407b8142000c355809b0d4e1bc437e808b118214e40ee83730d86059409f96a306e2230cb74864b2b6e01ecb5c80a90102182c03e947707d625040fd815d02522c7a054c5cf28b20fa406e937516fd01f601c860b207a0fac312898d1562337c66e80bd185901ee460853903ba2e64b5185cf062e10ccb74864b066614a403d804d00fa0d2c9ba81ff01ba02a42d080a321e23e2482a816926d101f60a0835b28ee035a03dc53903ba01ec84c8ef31f721d240fd907d015e3cb4114807c80f72e642b38fd91de23edc8758f87212e03ac3a481fb02ea043c1468f1d1e561c5c03d40d781463e2484c90e7120e3bcc7ed810d01e64e72051c56702de13b47ec906d1de1028600186ab2dd2026c35386f10dfa0dc41b985090a8616cc64f937f01cd026e0d386ab0de21bf4001808b0c9656dc1b986c3013645fc16781c1038e021c08880a109924b8c95587110372223a050c3710de21a9c4bc86d525ce020408f841516fd026e35586fd125a056201ecfc91ea9000e00181b110d2000e04586fd0de21b0c35386ab013619ac093867700560c2c041800307020f2406c82110412023c0ac400389a200c418588c1000614ec1e4821121aa436c86b8fb31f0a110c079828d1556013401e93690b42495c82185430829026e04d830b01161bc436186a70d560f2410890d521b6435c2218ad9212203cc14680a1060225e447084cf107e3ecc026816f01461c8481e840f151e135486840a38c665ea4907907b21a616f43cb8c368143436c86a830b010600d401680a10c660364982842b1e5241ec0ae90d3093e3552050c721207a030c207945916fd026e0458ad90c95023e86a901321ad022e06d81a7011e18e431f808b013603f435386c3014620fc30486450de21aac08084d1099e028411b823b2a6e10a41e4821121a2436c86b8fb320f63f5c86985bd0226035a050c037151e02840409537079208445bf41018dfa022c07e80830202036a047c6390c7e026c06d86c30c1206ec15782ad011d0406b5484be81b71bf435586f1162603f406d94d90796435c091900c81b700e437880fd0d8618fc31c809b0c1219141ae82af055a036c54783cf0e1a02040de815d006e133c4bc82e1136e271c4cf894d1395028e07e863f0d8618e404d860901161bf437885290d4e1aac27388e1047a051c08080a32b02046c1c9941f07f9046ea6c830107963ca486b811b024a04845558fd72e563eca0a3d1c523ba29b443141019626020c25f823d09924bd4180811b024a07a207ec08b0c8a1bc436186a70d560dc42f5810101fa2384b74944d099222241a3834510aa467c08f92ab1b7e2dfa07ec08b0bd6041407d810106e61bf437886c30d4e1aac28480e70ce223b436a818510aa10bc37886c30d5625d40f481a7023e03f2073c4d10a625d1204dc08b0dfa1bc436186a70d561194234846b097e041404182fb12f2238429785088117113c95594590d8612d41fe86f10dfa1aac043808b089651340a3808d06f2) (q (ReplayFast.packedGroup 6 0x1ee15383bb0c5e47e2039c5d102660e52031d2c105ae3dca02fc9ef00be555c60980630b62303c2ac8c0680c7555c0318c1280e31a9444b40638bde1584603405faaae304c606855d0bde154c1958c0e807b1a0c16340398d66000c356402580be1bf467881bd00722e7c1328683266a213442387e922d2018c5fa82ef06de00941d48a4123723364b1a85e907ea04ac9558a9c804b00e45cf8265037a00f461c9335108e45a40318bf506de21343f4868315825c14332802519ee019e955922b19d9009601e8c39037a099401c8b9f15825c141758665266a211c8b48823022a0a9430a884f00c62fd43c0927912d625b40338241218e04ac7f1850b0049019e30a8683057a5d84bc785a9012a55141fb966a80c700f41998d6a80bf00f461c805f17ea0b9c0e681bd15825c14132405f807244e45cf403d807a00e45cf839f033d00f64f38039173e0e7c5a282f115820b5c0de861500160a7c238934b04c900e6560803d109e1e0401c8ac0807b454c0de4039968a06f430a82d72b7e0a8467b83a1057100d6171964e804b599c6b54007800e08948b84007804a16040eb8006805f0b54123402580520094a9781d90032070446085390bc100a69f782de804b4fbc16f95572d3a07642f090930be617ec1098ed8803f081c03881fa801705cc99240058cf6134cab691848007000c00581f5000a0dbc18186c30d4e1aac2a1801f05ea173c470883f006600a4017831d0636079c45281bf004a1bc404083cb29b2104c03980630c8a18e41378a8302621cec2e7835d00ce1c345db85c711ea0c34218883b0d9e214c38783d9070e35d48d0803921f23be2012c003000a1a9c1b786c3003e0bd4470883f00660092017c003003e00cc353836f0d860bd4470883f000a0094001801f000a1aac361800b03ea150c353836f006600a401a81e9063e14f4496864516ba16d4378802e806b0ff44964033873e21a2014c0050d4e000c1b786c3003e0bd4470883f011e009645a820c803f002c2a181a703a614c40e881b10de21aac361800306de0c8437e800507965364040815900e61914b4f8b7e80171bf4002800306de1a9c35586f100165704495807f0a120c6c040801f034e073c1e594d900be215c20980930935007e3f5802d0a7247340f584832c162302005c6c3063a19ac19184c90a110016361800306ee0dbc35380050d5601ec01a802d0062009400580330dfa0b3c1138b13010e01f42068029003e09442da4029925626e200fc03506ee089c043802d00620b3c589807d081a482401e80290126007c163403d86360c7c01e407d89261fec208403daa16024c01e403380f6002c001800506de24ac1e3400b8d4e000c1bb8375280a238401a86c3005a00941b780050d5615ec29881d9044e2c4cacd808703be1034a01842900660f1c005407b800a000c1bb836f0fd615ec16788cb1626077c0e38869078e00cc361800306ee0dbc35388d30a5201f40ac403380060dbc1d493130de25362014c1d716fd001601980050bea000c1ba837706de0c0c36185290d4e1aac0d381df1186076410f81dd1fe610cc41f82f50b9e461411b931f29d63ffc0144053921e2f3201ed165058d00ce002860708c5001601984630de2000c01995c10d86222c01680250a6622e41bb8375280a11941f485fb0d4e0dbc470883f0a521aac7ff803d0b06041425f9585000a0c7418f8bdf047d00162fd8105097e5614219844b0952115c002848303e10016bbd821506060d7418d81db155208fc12f807b17623d240418927011620ec029884f10a61f6c8ff870f01220f7c23e82b5016a3f3c7d39065000a5e72048cc710bde31d462584190b81022e036823a810739dc7bc828d01063bfc7e08f9701d603d2041c28d0f7614342f781c310761b4c42787db08fa11ec07583ff26d101ee10a807b0936020c41d86cf108e022c5e59169182a1974642408b8aaa156465b4083815e450412d407b842a0f6c3db87b50f521c2c89f8053061e0c140e580a11dbe08f2029c6831a4100f67ff88c08067000c0fa803d000607d402980332b69014e361863b0a8900f6361826e80671a9c00181df0d8607641b784c9107e14c4355837506ee0dbc18185291186087c0ee84330053022c019803d0052014c8788f8921ce0a34079813680533d2c7cf80291d95014e276812d27463d7201ed0991fa204b47d64033807a159c0199098807b439c0518fb68067022c079856721e23ee47c4828d026d000e00180330156065433d873d07120efc01e818b00f6077c445403d800602ac01981950e7a0efc18584c909a248141c486a70d86069c33d84cf130e1aac13e852f0a86079c2fc826f081a4aac01e920f24c500f6a2c86c3096637447af8083243a35a4452830b06f614a495293051b2600f406c80910212014c1c380a70f1a052c2b58b3315c62c5c82e8b52814f37447af8d690212014c1c3856b05ae026c053410982a6042213ec003015600cc0ca873d077e020c0d384c909a2481429c846b20ad065605586c3006606544bc41539b560e1c144827d20e500f66c988a51fd61c243a0874d033a00f47ce41099b56086c1c3875b206a042482340398072054a070c03901c1009e01c8026861f00e46f2430d8072119a184c0390b350c1601c92fa80db00e403643018072268217dc0391465) (ReplayFast.packedGroup 6 0x1165a9824915c500a60008047003600a2013c04501a20cac37e839b166a009a04bc64d0b1657441ce8183012d03562e8977a819b046c0668219042d0336066828b0ac2088a068c5411f7e0452066c219042e179415180cd065608ac12a8553055213242ee96a901b6088c7d08124819b086410b81a5065608ac2a986a1055103163418ad680e7088403940bb88a6038a05cc39f01d902de0af831680cb0a84032409b82723e542b48f64812f0bfc0b04073834e083a02bc1891e81009e012805d199a0b340134051a79a083a025c2db004a009c05b84c5023204d44288c0116a632b46834043844201ca01dc2b70396091c0c281f703f63e8412d40198516081c00c816505e20ac434e862f061221743c581a5073e500c08897871d5e21541044019856225540884015876a09aa007c01b0d6900367ff800d0b0256ba006c00d00321aac00d8014801b1aac327810326be1d12004c1550012003401d800f1ff20a3480c403b80021aac80c844703f9003e006803b1122003c0aa8ed11ff23e8c7b080eb009a04340b492b5000213b435590148077003c006800902aa00ec1b78dc500021a9c259403b80863b447fc8fa30c923fb40b6828500020cf43558ff5203207f40b784470075010e14c80f080770134075803b0e261d9c0c382952a7a03c418180431fda34b404d4043860603ac15a82d91fda03d418f8f608027555c04b400f82aa00240068ff900023b440758dc503021aac466901903fa111c00780431e2a08047e3809500963fb415a80b90e461c7c3b4874d03d204fc181836f104205b400983ab0331012e0f4818127ed010e14680eb0076012c4ab82c5115a0ad43968fed0fa21c5c2ec903b0b4222a2007c00d00123fe400081552032371446686a7030225ec46988f906923fd402b82c1202217242de89c8801b00241ea800d00020554007909d0e9241bc141804f1dca03a401d86ab029207f2007c00907aa3eb484e816b00120f5477280e9001a010c10d875d0eb600ec00081550d5607f46de9501001d010e00083d502aa010c355909880870f54200400fa0820a0ca3b906e801b00241ea8ee501d200040aa86ab213a07f4223800d1f5a05e423984ed00850036004800102aa1a4435581fd02f20f5484e844706de3b940748e1b107e139c2398042801300040aa80090d56435a004c155001240348488051001a3bbc01d80ef02f2436c1468447001e03149b485a128b1003e01d844702f215a40074051809e013483d87491f65003e44d9682801b00040068577105100360aa800903de03940f94009a12240340aa800100123ecc066816b009a03bc00780d10019003e77780c520a60a140074009a01a00047778e4d01de1a44181815501a202ec0629053019a00247c28117062a1aac86b8179001e353c028907b21a619e468f400981de0c0c0b88009001d02ee0aa900d0002034434883130176033400640d1851a436a066c6ab21b6111c86b400d863e3e140b880011dde03bc00782d7001902ee7268051009e434c83d8679069e20fa006c0ef06060c7c7c280f51f6605c4777803b0d22362c66888850e2e1d8c39d87230262003400980bb08de1aac86b82332a9e436c86993ff20f63fdc1a7823528f216acb85400f80760c0c04d871522ce003c3b68f8504960c7c8294073819209e2034c615074a3a7432c8e9b0ef5012619586fd092e000407f807300d204bc138864f2aae012406a4069892e0cac37e800101fe01cc437886d0bde487c2b29033058e1a0c99a84c3109a1fa40668047032a5ebc07780d10d5201a428591351f86138426f828d02d21104ab540cd8dfa000407f80cd01a2063c14d81b4819b1bf400080ff206603e406640ff83be008a039c07301f3149409740738dfa062c0ca934510a61c3c0399033019b1bf48668177032a04bc89a828f019a12f407f80f9225e3c0c7a284451061033629180f3092e1bf427a8d9d052e4224040906b009e5a6488c85a3019a289c4e380e90d065872039c2d30dfa085400883dd075204bca97827100e6047a0cac6fd219a011c1eb890d2065062e37e849701a21aa4291807f2d32062c32784bd0afe17acbd79557079d062e23a88dd23e505ce2a8810882a706c442441378de20ba2084c27f0212028caab8a1e82130424aab81b9143d04ce9d09340821328441958a13092e280c13f868323aa130c42687e9025e142c97284df0dc62862051c32b02b240c4084812d108e13240d880a30c2a44fc35c94690a7a18bc15096d908ae1472096d335103e269a084c1590ab227c404189be805345c401440f38212125c079411584421bf490f832b034e5c343f385870b1219b401681d5097a3a22084c0ab0442042419584970dfa008c03f883b09ca1b3c423913f022a2abc2f781a707d24af455141158d361584b6c8a5a8213157c2ae832b152d041637e807e81e7555c1958aad15262ae48ea884d0fd204bc28592f307ea0ffc7a640b58d1e00e2057c39f000102ae05195571369028e05586e101460cac0ac40ab935215844d240a783624c9a051c9b50ab22692019c1b100650286341849a812704a42d2409182da0ec41d98a64800b26041ba8004811f2794913408ba4fa4b8498e40838c5e01ec42588470ca61b3203fc68f092e487c9558081251e1144357859f25c60c8203ec52b2001)))) (q (q (ReplayFast.packedGroup 6 0x17c2f180ea81e3017c07585570bc500f602f80eb01e205b401e930281e3017c07883b901d60b9cb8282c681e303ac30a805f00422b9a077c5570aba2f140188bc281d703ac1178559024d03b648890c281d703ac2f780730242157c09340eb8062157409040e99066004a072c69104a2558a071cb7b0c95030610883c903d902ae63580c0806302ac01840ddaa5a5972018c03100e716c4009403180621f9c0168073279a5c9c0094031806201ce2a086fd0b1100c600985411116037401680310afa4f34b868073240a2fb206ec0131116161c01693cd00e6004c10185390c0e14dc33d9461111600c490286f3005a03741a9814f047e0dfc8d28325029a1d8206ec3c91c861f9c016854103625b241bf40d187fe11ea066d65706b101a616b8068818b3f542b48fc48173069c00940b3ab6a004a055c2210025013e0228012809b013c0268faa81470e7c065406b9eb23c141618f5680b3069400940498aa6044a00ad1af04a5004e00a80a3019a004c02c80b313e9004e06680a3002601240ac806b0aae275202cc0cd014603140358059002601240ac96c9025a213c42687810fd202ac05c8615255602041fa82411d3a2704b1a89c2817302ac2ab80b8819b028c062955700d60164009804902b200545008a2b146e4cd4286884d0fd258d41fa81b12556293c972959b141d028e06286c32aae004c03580150146132450089df14564cd44278781139a03344f682f70486293cadf80aa819b555c00980a3139a01ac4ef805906be0ec403180aa818b555c0098049118902e600985ef146234c451040afaf4a1e6c385930e80d7005403580af1402004c05980a313e902ce0598847227e005434d81ac8167004c00a933513e502be09b806b802601241cf80010de20e7c065815900d602bc874856b202d02be05c839f05e24824057811d2bd502be1cf80cb1b6a192c992406b815e00cc0359557118902be05780c50a7e02ca062c0af00d6056400a88e702e627da059c0150026028c500406b815e01ac00a801301461bd450040af816602bc0ef81c703b2000406280031231031605980af03be00042bd81288167150c2a39557145902be3488015002602ac30a881f109e21343c087e9015e00cc2a089f500be27cc0ac92bb0d0627ecb1a867307ea3a7412085b4815f004c0118128806b45a48fa82ab265e1edc1d5835f22c600d49c483d901de043c142819b05ba1d5202cc0130d06273a00ac0ab015e004c00a815906f6047c02c80b31456463c4e040b380260a9430a837b2f260c0405989cd0aae270a059c013266a21343f486830c2a00840538a37025617a202cc37b015e0f3408f8013002a05641528615014628ac4e686832e0a5e4c8f182d700d2587403182e113be085412080b106ba0fe481691090c8a0162057c0af06f604da057c37b0de202fa053c2a505ae01a412088530e1e211c8b4837d07b20b8455a40158092004e00a837b002606ec00980af0d86029c473836f016607148c893d92ce2246c6768ff68027000400986fd01a102ce00a837b2aae0f3200ac231014e0bdc05786c3002a000c07080c501ba020434785dd19da51dc0598358818b029c05780e102ea000c00980c502b20bdc06686a511c2155c14840e183620472066c0fd015e06c413582a105ae095c43b81232cba4bc200ac0a701fa09ac16b8013002a031489c817500524a3c06e888126a503160578257020a1bf424b80dd02460ffc2a0818b22325a6435a40af815e0cac17c8012815f004c130855d0521029eaab80e301c2029c05780dd04ae09a406280e30522130c066887d02e9029e13480c5015e037412b80e30522130c06680a702e9038e19580c501c6029e009955702b2154c053826081c7095c05780dd018a09a40098175019a1314130963f01a305642ac8108819b004c34e86b9106e216406640af81fa020400982690d3a09ac95680af06c9033600983b30d3a5b3c13540c584d208c417380130d3a4e4413540af90aa05ea020c25f008102265a9805d168901160668219004e01140358a5f0c2a2d3417886912ef60e7cb4393b5053e17f415680cb2f0e0ea457788551692201c373885d168e1e048ad406b8dfa02ba022c0450066009a022c2191f51009e01380cd034a0bdc1df91e72f0a574c2fa8045043201ac04485431da902260d28219011101ae01380cd034a0bdc1df91e72f0a574c2fa8045043201ac044c8491da901ae01380cd034a0bdc1df91e72f0a574c2fa80451f7e04a2022c6fd0442125c0c8802306ae5ebc8d28f5a804f033410c802715c62bd402280c4804f0334071861501120334013806b01c6039430a9153109a1e7406883a90766086469b911e81cb2b6c57796d5269e454a071c02701c6297a035c02700d603140358a5f00d6038e2ac8a5a818b0864532406b819a08640358ae315ea01163429153109a1e4c9c4824101020112035c0cd0c2a01ac044cfe115a6031456f8855255a020456e808915a9031606286c880d701ac0668615034a08648a9884d108e1e7489f80d107525b541ea83b32f0a038c42a8af10c4e1a6409d911e81c74ab48cd91a301020a5409e8249207d034606686850d9203445778d17169103462ac80e31a2e2c8a035c21907ae034406680e300d62b6c2ac8ad481c72bbc06dc55915d10346571835f15e9) (q (ReplayFast.packedGroup 6 0x126c01e805703410246aab80150052013c03c80d50c2a215412f8ecd0f0e1c2c3be8e9d04820204650407baaae010c00a804f002600a403c96b900f6024404fc63119450246aab8043002a013c009802900f25ae403d80d5187e172c3c38d151d9901ee35b862f00f6463c1508091007a0264329865b2582166460d40999a2a0d92048c1a7283e0364616407b81062a0203cd5571a0601e44fe918f158901e603c8ac52aae340c1da862f01425af203cd5571a061a7404c8bf880d34b04427817d10a9015e347860a809f555c00a804f0ce62d3452f943f0c6900a6009955700522d3400a805f0c6e297a014d5570b2616e400a86b7008618ac0148013034e0f0ca2d91c5007a115c24d861323aa213c40282a10122555c34186130d922b22014c0132aae005402180292d7218ac02b8699237a216438593350935015eaab8029187e328c15395570c56164c24d80d50c2a058c017d6a3007900a6aab862b0b2600a4b5888252ef60ea401e829f0936184c34181630d92328a014d5570c5600a45d28a6b0d320ed41a196bc8053555c31586850052337c55886990bed00a624d869f0d0a18ac2c986b7098632b401783b50d0a18a4b5e803d005205b2017d55719462ff406a862d054218542a18163007900a62a1862c802b555c123822b076a010c00a823b005e09348eb885f0e1e21743c587810d321b0c07382a105ae0d94757825f04a6038417b824f07b24a341ae82bb06b20d5405a85dd077e17c4014402faaae091c1da862f10aa097c07382a105ae0d94766869d0d361e1c12982390efa038417b824f0bba4a3415d4015aaae08ac1538247076a18bc02180e7002a01ec9cb82d70ef60f641ae802f0a8600f404b824101020aecadf8167049d00beaab8247045618bc00a804300ae0b9412788e72aae00ba02bd5570086091c115837b0c5e005405b80e7125e0b5c24d82a7076a179c6ab82392c2e5b9c1e640438086015caab82ed048d015eaab805719e2555c6518b4d1a7e33fc040824100d22b2202bc083167e157c58f4043aaae010c0d98c3e8087555c02b80130bca09cc0218ac901ce2aec535816d076e126a021d55700ae004c2f2827300be0b5c0218247049e094c31792168087555c02b80130bca09cc02f8043174a58045fe40438c2a0b5c150862f00f2010c04082411d3a17b4a12877a8087010c5d0869d0bda04f41248b5e80af004c02b809f014e3b7204fc01300ae027c0418b36814f015c02f862f00f2029c1338cd501b3185434d80a125d1029eaab80570abe036204fc2fb0471015eaab824719e2126c06a86152696213c3c08057187e011415082d71d3a09040408cff00ba5a1c178839f075211c202bd55706f65ae4aab849b048e0354678934b19be06a45fe82db0d06213404f80571a060a942ad884f0f161e0430a8b4d05ae07e431591b080af555c1bd824724c609b4b338b4d2d7245c402b80a6813f555c2638ba500ba0b9467f96190d1e182c681407f87ae372a026c0790025005e355804d0c9e005c06491712439005e026864f18d601fc00b803d26da47ca026c07f243e1aa40c7800d08a60e1404f8527008e15943b0837106ea0a5414c9135223240cc41f88c9009a3dbc2208f1f2d0501fe0c784510a4e125c03f969881eb03e407a80f901fb555c1e440f9910e00aa07ad55704224362079c1cb05ae085a078c1df2f8103666448c930aba328a008c00d0021025e30b8e9c8057004c04b86fd0055025e10c85e0808720ec5d092e88057028c0d28497044200ac1df95d323ce0bdcbc285f528820d5c8d2812f019201447ad8096805708840d2804301b2390c09781eb092e598c0158f5b1d82193a06cc04301b212f4110858881b30884021849701460694078937f01b207ac01595e7025d03c611081a50415005600a80e681df4d040ae40eb857e07ec103855b004903560798ac880f303c40c6401d8952007202fc0450ce501665978fe6807b016401e955703ed0166aab803d00b22de45499153109e1e0401e9557162e016454985ff01d6180a02cc0d500be01640d89557007a0e7c17896b125962a4c2ff968507520a7c498405980f2555c01e80f9109e1e0402c801301de598202cd557007a03e4427878100b22f2400980efaaae00f406a805f276a2a4c2ff8603162e03ae1d08e9c80b3555c01e80f910a61c3c07585ef00b22de41af83d92aae00f4b42405981aa017c02c882c81d7555c01e80ef18e9035606a9557007a01e463a80eb01df153c63740eb807a555c03c8c75162e0dec7d28529122a2a4cb4281c881ab035407c884722d217bc03c837b007a555c7d28b172c5e24540c98b791fe604a206ac5ef002600f4aab807918ea5b9c2578c6e80f3555c01e803118de0cac32a85ee807b004c37080ef10b21c2c01e81a501d603541cf977b28060abc37c881f00f1035607788590e1603ac07a8685103e299a051c0a301a903e699a82c681df00f407c83bf008a476407785ef0656251a07cc0f9007a011431781a5288a5b6434d88990bde09cc5e1832b127903e6075803d034a4c8c022885d10b21e0438580f50d0a1414533822d010103d636680ea81e30ed4022403d807a03c419585ee81e300f4018805f01d615740418b10807b017c1d780f10bde00f402f80eb01ea154c2ac8c491616239c48a8b6c81eb) (ReplayFast.packedGroup 6 0x4ac1fa92ab00be06941cf8d4b00de21a4002405f8002005400f9335109a1fa4341963507ea4aac2f4812b0986024c95d88d5007a0b8402d81290029016e30e86c30006150c232832d192e0a743dc401b823e006c00f805b103e010a02dc01f00b61a04025805f0101016e4239169023e016c02fc2410086211c8b4884f0f02047c00f86151d3a3b7c02f405b803e010c76f803f1afe01141ae92dc8037007c09c804f05c60d7c00d938904820204025861f0085006e027801f0f26213498740098012009400d8013003e00542f2802702721b34427878100d6185474e82410aa2020402d401b802a002401285510035018e2a880148037007c00b811702261a0c27881148013004c0d3945b1fe65e8401e800900364aac71f80b48037007c9a2884722d2213c3ed8015024e028c053973901263b7c09e4009802a007c009945b007a4d14427878b0f021f6c42386132f42181c2f981a71fe604e4b7386a1108623cc01385dd01e20ea400d81e5014e018c04c82a11d3a171400491a9013618c418380ba814f007c30980a700a25cb2051c113014e3b7c08b40a183c6079c7f840998542184c35b81372dea01ec05d8d31002d02565ec8d3116b5023602f801280fb1554b1a868b04f501ce69281e11bcd01b6049950d00f100ee2a98014803f036401d8105003e03e476f87ad0f1601b434781031ab23abc07b401f80da020406c803b020a004c0d2810301e64ab4150885501ee3abc3cf878901a2205c416801e80db01cc09080d90b2200ec082806d01fe041c34384c3126603e41cf807d0f22209400a803d188a039a03ec02b01f101b6039801300da20cc06a40738242034401d810505c603641af8515020500ee03e803b0062005201dc03b01fe1554073403b811a01f447380730076004c30c815b078615bc13697692191023603e8087ad46004a03bc013128a0bbc1b7923702b618f4692898312c20514955840b04a2430c03b88751186068c069820a80fb01f407f80d500db0cac0368014810b09cc009407d89ce03aa036c55101cd01ae05385510141016e084805d00f5016659480211845011e7d0813c807304d40864029859201b407c400980025a8c2e78003097e5204206965d01be03ec95593e92b6a5bb4105820f0752002442a9263007207d412f8429019e521c0ab8e7303762d94022800100065974ada860708ae595cb51803d0c8a12a400a8029268a184c42788470fb61e043c5913f08f6011c02882d7012e01f424282ca80a313941ff8042808f019404c4029802a00ec2ac800d848a09ec4aa810080130004001965d2b6a181c22b80fb041e082cb7692ab01be0214b51803d0b9e14a432284a9002a517c6d280fd04ee0dec022977b04ba469417e8aa9006e042c0ab80090032155c01d400996ca37549a28613109e1f6c23d82750e261cdc3a7819d00d60314098871906be00a2000c009002a00340008a7300a2004c815815b02a2016c857815701820dec0d2804501461ad4a9e80a925925a3c42a846f09f2140436d8bb700b2146c02380952a8a0c441b6405b810e02349f8805a80a30054006800114e6004c09d81a5027e479c1df8050827f015c009813b01460054006800114e65a8c05486b480ab0ebc1d580550aaa043a09dc015001a00040609667017d03ceaab80f28273555c47840ebaaae03aa060d55701810226aab80888033555c00c403baaae00ea005d5570015007eaab801e804b555c0124075aaae01d209ad5570269023eaab808e80bb555c02e406daaae01b209bd5571bb904b6aab889e8253555c7644127aaae223a092d5572f7d048eaab92588243555c15b411faaae2f8a08ed5571861046eaab8b3c8233555c5cb4117aaae2f5a08ad557164d044eaab8c208223555c571410faaae2faa086d557173d0426aab8c9a820f555c12d4105aaae08f2081d557042d03feaab820681f3555c10240f7aaae07fa073d55703f50366aab81ca81ab555c0de40d1aaae061205dd557170502deaab8b6a8157555c53840a7aaae2a82050d5571581027eaab8ab88127555c6204091aaae338a03dd557195101e6aab8b5280d3555c5d3404faaae2e32025d5571999010eaab8aac807f555c6154017aaae3212008d557196d003eaab8b328003555c00785e100360002007c01300125a8c0d3800f14f6004400b80aa80235e8428f803e801f021c8b8803f2f41003600481df00010026009955700125a8c006800f0012003405d86c10001003e29085e0801b002400a842d043e1ad47ff864f096a17acaab8009002a10b410e86b51ffe193c24682990102163c30e911b042a5a8c0254009aaae0054021800d001e520425f821f020e10b412c80f7012644e41e48008801f555c225845309f245bc2f0400daaae010c00a91db0c9e013c00686b50bc20e048b092d4801b555c00a91db043e013c32782150086487c008800d00ae242400782430526429c0a192370097012c7d485530ab20bcc76191e31531015eaab85e0809f2fb400684f88087069cb7393e90a7219b46358c290d5900a6068813c802b010c00a8029009e004c03c807b012201a404c88590e1621fc272885500ae02049da92ac813347647df816c80d30ed431780990ca601a2048d55700860054014804f00f201ec050809f01210286aab80d50752054cb588543174a))) (q (ReplayFast.packedGroup 6 0x211c89f9445179d00260098003000e001413985e5008a00240d7815d0d3a002c1b24009802a00140008049002a001400180070002011413989550aa60aca000c007000600041d48843002500060018007010a004c0018007284200f40d8803309921b140028001002a011435089032dda173c47085dd001a140c0a08157006e003c008869d23b2217442d87810f161e7400480ee802306bc12280bd008e05b2007c003000e06c435088e10cfe1774bd08457000a01143179421007a00cc35c86130b1a0274472884f0cb644dc0b640078026000c00788330022005c0028015000e156490a4011801e1a440018005002a239c1b78945002240c41b782ef06521a440ad923701da18f200bc00f000603a400b4011804e000a007c011001e005e17680048023003c0098003000a000400a8529002200a400b8559050d005e002801505a2005c2ac827a802f001400a801710b6216442f879d0f521c3c7e5837d0556156400184e7000a005412281970d3a04ca00bc005002a15648eb824504520d7c0208854801f004c0008003000a005400780170022516c01e890f0c26008406d4017800a005400785590aa6020c58e400f802a023c00980010006001400a801128b600f49a28847227e15645b38baf015e34542ce400b84be098c42a8146800f00ec002400380ae000c043803c8007002c00386130006001401c80588017002c7df80128017004c003861300060014022935d007247645ec40078006001c05640098c2e0192003c0390009000e00a8003000a004c16a8fbf2ece020c0a540038172566c01e8003001e002a001c0130016000400184cf002e235c1d48007001203749314009808a0014542809d0011005e00580070002000c00d854301ea5b240dd400b8026006400586192d52022c00b803c803300b400592ab07ea001c002801525ea00f4aa79263150a004c02296cf10b621643f4870b23aa01f400c402d800a0054016837b076a0232005c007000a002c01780350072322c2408bcc8073155c00a4035850e0a04707827a805f156400a402d8ab21332006c6a50c01002e009801525ea00f40038005008a002434188e50aae04f404a816c8013001400a80190aaa0032003c00100061b0c0048007111a00b41cf800b1afe032c071402d8d86001c4468015000a15642ab82d500a65d9a003c007010e00f4019800f801e133c000800301b9003e9318016800f000433d84c1002a0024043803d0d22000c002800707f209047fb885527b21acc1d4850b014a156406b800f1949001eb3387eb005a00042688003000e3fdc0db93d924063a3cb164007a2e20004016802f010e542c33d803d0006431c859800705be149c5f8845300fe05fa017d3ef1add00b600084d10cf6021c00186c307fa01cc0508ff727b20d6490187eb002a00b406191710971006e95584cf2c26597200bc005002a15642ab82d5182e323402a800f8d06450a004c0e5255602d42288b551db2002446780b28013133c26892e30356150c06381ea800b000400f8005001e1a0c99a884d0fd2005c00d86c3000600bc44684c100ce00540708303006a027c08e8529003e002408d403581c20bbc18185290002007c00a9335109a1fa434185e92c6a04ac1fa805b007a4aec0288093001201e2017c01b002e007c00a800f266a211c8b4884d0fd2001401a8039002600fc02192bb005d010e0368068807f0054b64803d0aaa4aec03d4039800a003c00b801b006a007c99a884f0f020464048811b2b7e027a01ac0010006007c00a9335108e45a442687e90d064aac3478ced07ea142cb1a84df02321304338811d2a1a046a00dc0170246009200bc01b002e0094002800f003e1a0c99a884d0fd2131401a805d00c6211c8b487930026056c1398039255602041fa824128ee137c28580cd06ba5f44089403984e6024ca86808880370014007801f0d064cd442687e9002e00942628035109e1e0400d40358d220dbcb3389450a1658c499c401b803e00e405580810c2a090474e8110802f0004002801300235ba40d38070801f010c00b8011000a007c01a803d00c2213c3c0800f05ae0a8404b801b0482013c996869106de251201ac0170022001400782d70542006c02780278d220dbc03b401b803e1a142f68241049202040254017803e006c013804322a6211c8b480172d9200fca86800e802f007c00d804322a6213c3c087db002a00f400b801f0c2a5cb41fa92ab009656fc0074027804a156c00b401b802a006c0128551002d006e0028043002614a402793b5007e007c00a800f00130b5c0e440058026002400f801500361a0c99a884d0fd20014087963507ea4aac09e92bb007a5a8c03a4005803e006c3418009000a00d40d2802700be04641af92dd013d017e1d8801f002a4cd442687e90d06130c2f496350d4604ac1fa92ab00be0b8c01c806901564aec8f1961d007a0854058854303d5017e3ce801f0d6e20e446a813700d2581442a4035803e005499a884d0f261fa442386830d6e04b401a81a9098658d405b8d3307ea4aac0494035a2d2007c08c811d27120eacb2a92df2a1a090401a808100ba0242002c01f00364cd43418009000a017c08e84f10235017e00f977b05e25a1c1cf811b013e0a7c1d4861506c50016000801f002a4cd442687e90d0606a42f496350d46) (q (ReplayFast.packedGroup 2 0xc4000832b0002000c002802480070004001801f000b1bf4002802b019202fc0269109227203f2001c001000e000c01e86130026088437e800500461624285801c800f000400384970079001e092855d13ad001609780008007125c000c005000e004c022862f000609cc00a80010012154c13293350ab2) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37068 : (runProg 6 (evenMask 217) (s37068,get4 s37068 0) p37068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h47 h64 h78 h86 h87 h96 h103 h106 h116 h120 h123 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37068 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R Z7432 u116 116),(R u1 Z4 1)⟩,⟨Z742,(R Z4978 u15 15),Z742,Z742⟩,⟨Z1734,Z5498,Z1734,Z1734⟩,⟨(R u117 Z2748 117),(R Z6410 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z167 68),(R Z4101 u15 15),(R (R Z7596 u30 30) u64 64),(R u68 Z167 68)⟩,⟨(R u4 Z978 4),(R Z5108 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1952,(R (R Z5712 u103 103) u106 106),Z1952,Z1952⟩,⟨(R u57 Z2951 57),(R Z6614 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4368,Z7782,(R u68 Z373 68)⟩,⟨Z1282,(R Z5228 u87 87),Z1282,Z1282⟩,⟨(R (R Z2236 u111 111) u123 123),Z5845,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3318,(R Z6877 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u68 Z580 68),Z4674,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1471 u30 30),(R Z5371 u103 103),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2499,Z6182,Z2499,Z2499⟩,⟨Z3531,Z7123,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3797,(R Z7457 u46 46),(R u65 Z23 65)⟩,⟨(R u78 Z788 78),(R (R Z5012 u15 15) u106 106),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1790,(R Z5541 u103 103),Z1790,Z1790⟩,⟨(R u117 Z2785 117),Z6466,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4169 u86 86),(R Z7656 u46 46),(R u65 Z207 65)⟩,⟨(R u53 Z1027 53),(R (R Z5147 u86 86) u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u47 Z1985 47),(R Z5736 u103 103),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u57 Z3014 57),(R Z6670 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4510,(R Z7822 u64 64),(R u65 Z427 65)⟩,⟨Z1329,(R (R Z5262 u87 87) u103 103),Z1329,Z1329⟩,⟨(R u124 Z2278 124),Z5974,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3373,(R Z6970 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4905 u15 15) u86 86),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1533,Z5397,Z1533,Z1533⟩,⟨Z2560,(R Z6253 u30 30),Z2560,Z2560⟩,⟨Z3581,Z7179,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3861,(R Z7502 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨Z864,(R Z5035 u15 15),Z864,Z864⟩,⟨(R u4 Z1834 4),Z5576,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2900 120),(R Z6518 u46 46),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4218 u87 87),(R (R Z7696 u30 30) u64 64),(R u78 Z269 78)⟩,⟨Z1134,(R Z5171 u86 86),Z1134,Z1134⟩,⟨Z2083,(R Z5767 u106 106),Z2083,Z2083⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6733,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z493,(R Z4556 u106 106),Z493,Z493⟩,⟨Z1363,(R Z5286 u87 87),Z1363,Z1363⟩,⟨(R u78 Z2378 78),Z6044,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3422,(R Z7026 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1592,Z5445,Z1592,Z1592⟩,⟨Z2639,(R Z6309 u30 30),Z2639,Z2639⟩,⟨Z3632,(R Z7283 u46 46),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z3935 u106 106),(R Z7545 u64 64),(R u4 Z149 4)⟩,⟨Z922,(R (R Z5067 u86 86) u87 87),Z922,Z922⟩,⟨(R u53 Z1891 53),Z5673,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2926 57),(R (R Z6553 u30 30) u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4292,(R (R Z7747 u30 30) u64 64),(R u4 Z335 4)⟩,⟨Z1235,(R Z5206 u87 87),Z1235,Z1235⟩,⟨(R Z2159 u46 46),Z5802,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3211,Z6800,Z3211,Z3211⟩⟩,⟨⟨Z543,Z4618,Z543,Z543⟩,⟨Z1396,Z5322,Z1396,Z1396⟩,⟨(R u47 Z2418 47),Z6118,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3477,(R Z7072 u30 30),Z3477,Z3477⟩⟩,⟨⟨(R u78 Z695 78),(R Z4952 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1659,(R Z5471 u106 106),Z1659,Z1659⟩,⟨(R u53 Z2725 53),(R Z6348 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3691,Z7363,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3762,(R Z7440 u46 46),(R u1 Z10 1)⟩,⟨Z752,(R Z4994 u15 15),Z752,Z752⟩,⟨Z1744,(R Z5522 u106 106),Z1744,Z1744⟩,⟨(R u117 Z2752 117),Z6426,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4120 u15 15),(R (R Z7629 u46 46) u64 64),(R u68 Z171 68)⟩,⟨(R u4 Z986 4),(R (R Z5128 u86 86) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1963,(R Z5718 u103 103),Z1963,Z1963⟩,⟨(R u57 Z2955 57),Z6632,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z384,Z4392,(R (R Z7793 u46 46) u64 64),Z384⟩,⟨(R Z1310 u30 30),(R Z5234 u87 87),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2241 u111 111) u123 123),Z5862,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3327,(R Z6900 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z587 68),Z4691,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1475,(R Z5375 u106 106),Z1475,Z1475⟩,⟨(R Z2504 u111 111),(R Z6194 u30 30),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3539,(R Z7132 u30 30),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,(R Z7475 u46 46),(R u65 Z27 65)⟩,⟨Z811,(R (R Z5019 u15 15) u106 106),Z811,Z811⟩,⟨(R Z1813 u103 103),(R Z5546 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2818 53),(R Z6486 u116 116),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4186 u86 86),(R Z7666 u64 64),(R u65 Z214 65)⟩,⟨(R u53 Z1041 53),(R (R Z5151 u86 86) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2030,(R Z5742 u103 103),Z2030,Z2030⟩,⟨(R u124 Z3094 124),(R Z6682 u116 116),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z436,(R Z4518 u103 103),(R Z7833 u46 46),Z436⟩,⟨Z1336,(R (R Z5268 u87 87) u106 106),Z1336,Z1336⟩,⟨Z2295,(R Z5989 u30 30),Z2295,Z2295⟩,⟨Z3382,(R Z6992 u30 30),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4912 u15 15) u86 86),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1553,Z5410,Z1553,Z1553⟩,⟨Z2585,Z6270,Z2585,Z2585⟩,⟨Z3591,Z7220,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3874,(R Z7511 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z882,(R Z5041 u15 15),Z882,Z882⟩,⟨(R u68 Z1848 68),(R Z5655 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R Z2907 u116 116) 120),(R Z6533 u30 30),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4233 u87 87),(R Z7719 u46 46),(R Z302 u15 15)⟩,⟨Z1146,(R Z5177 u86 86),Z1146,Z1146⟩,⟨(R u121 Z2121 121),(R Z5773 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6742,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4567 u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1370,(R Z5293 u87 87),Z1370,Z1370⟩,⟨(R u78 Z2390 78),(R Z6064 u30 30),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3428,Z7038,Z3428,Z3428⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4932 u15 15) u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5453,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R Z2663 u116 116) u123 123),Z6318,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3639,Z7300,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4056 u15 15) u87 87),(R (R Z7562 u46 46) u116 116),(R u4 Z155 4)⟩,⟨Z941,(R Z5080 u86 86),Z941,Z941⟩,⟨(R u117 Z1914 117),Z5679,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2931 121),(R (R Z6562 u30 30) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4306,(R (R Z7755 u30 30) u46 46),(R u4 Z345 4)⟩,⟨(R u57 Z1250 57),(R (R Z5211 u87 87) u103 103),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u47 Z2194 47),Z5816,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R (R Z3260 u111 111) u123 123),(R Z6825 u46 46),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨(R u4 Z548 4),Z4644,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1418 u60 60),Z5332,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u47 Z2461 47),(R Z6132 u30 30),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3491,(R Z7078 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z699 78),(R Z4959 u15 15),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1692 65),Z5479,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2735 53),(R Z6361 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3710,(R (R Z7394 u46 46) u64 64),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R Z7446 u30 30),(R u1 Z14 1)⟩,⟨(R Z756 u111 111),(R (R (R Z5002 u15 15) u103 103) u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1762 u106 106),Z5527,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2760 53),(R Z6442 u116 116),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z175,(R Z4134 u86 86),(R Z7643 u30 30),Z175⟩,⟨(R u68 Z999 68),(R Z5132 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1971,(R Z5724 u103 103),Z1971,Z1971⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6646 u116 116),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u1 Z395 1),Z4418,Z7803,(R u1 Z395 1)⟩,⟨Z1315,(R Z5250 u87 87),Z1315,Z1315⟩,⟨Z2255,(R Z5915 u30 30),Z2255,Z2255⟩,⟨Z3341,Z6932,Z3341,Z3341⟩⟩,⟨⟨Z595,Z4705,Z595,Z595⟩,⟨Z1487,Z5383,Z1487,Z1487⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6210,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3564,(R Z7141 u46 46),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R (R Z7484 u46 46) u116 116),(R u65 Z31 65)⟩,⟨(R u1 Z825 1),(R Z5023 u15 15),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u103 103),Z5558,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2822 53),(R Z6492 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z228,(R Z4192 u87 87),(R Z7677 u64 64),Z228⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5158 u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2055 u56 56),(R Z5753 u106 106),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u124 (R Z3101 u123 123) 124),(R (R Z6698 u46 46) u64 64),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4528 u103 103),(R (R Z7844 u46 46) u116 116),(R Z461 u14 14)⟩,⟨Z1340,(R (R Z5275 u87 87) u106 106),Z1340,Z1340⟩,⟨Z2328,Z5998,Z2328,Z2328⟩,⟨Z3388,(R (R Z7000 u30 30) u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4916 u15 15) u86 86),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1558 32),(R Z5421 u106 106),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2608 u116 116),(R Z6280 u46 46),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3596,(R Z7247 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3878,(R Z7521 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z899,(R Z5049 u15 15),Z899,Z899⟩,⟨(R u68 Z1859 68),(R Z5663 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R Z2911 u116 116) 120),(R Z6538 u30 30),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4252 u87 87),(R Z7733 u30 30),(R Z307 u15 15)⟩,⟨Z1154,(R Z5192 u86 86),Z1154,Z1154⟩,⟨(R u121 Z2128 121),(R Z5782 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6783 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z526,(R Z4588 u106 106),Z526,Z526⟩,⟨Z1381,(R Z5301 u87 87),Z1381,Z1381⟩,⟨(R u47 Z2403 47),Z6080,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3445,(R Z7049 u46 46),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4941 u15 15) u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1611 32),(R Z5457 u103 103),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2688 u56 56) u60 60),Z6328,(R (R Z2688 u56 56) u60 60),(R (R Z2688 u56 56) u60 60)⟩,⟨Z3645,(R Z7333 u30 30),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4078 u15 15) u103 103),Z7573,(R u68 Z159 68)⟩,⟨(R Z964 u87 87),(R Z5087 u86 86),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1925,Z5688,Z1925,Z1925⟩,⟨(R u121 Z2939 121),(R (R Z6568 u30 30) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4312,(R (R Z7761 u30 30) u116 116),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),(R Z5217 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u47 Z2202 47),Z5822,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z6842 u30 30),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u4 Z557 4),Z4651,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 Z1429 124),Z5354,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2491,Z6150,Z2491,Z2491⟩,⟨Z3500,Z7088,Z3500,Z3500⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4968 u15 15) u103 103),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1703 65),Z5483,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2739 117),Z6378,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3726,(R Z7409 u116 116),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R (R Z7451 u30 30) u116 116),(R u1 Z18 1)⟩,⟨(R u32 Z778 32),(R (R Z5006 u15 15) u103 103),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1782,(R Z5534 u103 103),Z1782,Z1782⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6454 u30 30),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4160 u86 86),(R Z7647 u30 30),(R u1 Z182 1)⟩,⟨(R u68 Z1010 68),(R (R Z5140 u86 86) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1975,(R Z5730 u103 103),Z1975,Z1975⟩,⟨(R u57 Z3010 57),(R Z6658 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4480,(R (R Z7814 u46 46) u64 64),(R u65 Z418 65)⟩,⟨Z1322,(R (R (R Z5258 u87 87) u103 103) u106 106),Z1322,Z1322⟩,⟨(R Z2268 u60 60),Z5962,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3355,Z6947,Z3355,Z3355⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4730,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1497,Z5390,Z1497,Z1497⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6226 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3570,(R (R Z7168 u46 46) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z35,Z3837,Z7495,Z35⟩,⟨(R u65 Z845 65),(R Z5029 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1827 4),Z5565,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2893 120),Z6502,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4200 u87 87),(R (R Z7684 u46 46) u64 64),(R Z249 u14 14)⟩,⟨(R Z1098 u30 30),(R Z5164 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 Z2072 120),(R Z5761 u106 106),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6717,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4550 u103 103),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1348,(R Z5280 u87 87),Z1348,Z1348⟩,⟨(R Z2345 u111 111),Z6010,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3415,(R Z7015 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z640,(R (R Z4922 u15 15) u87 87),Z640,Z640⟩,⟨Z1566,Z5429,Z1566,Z1566⟩,⟨Z2613,Z6298,Z2613,Z2613⟩,⟨Z3617,(R Z7252 u30 30),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3882,(R (R Z7530 u30 30) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z914,(R (R Z5059 u86 86) u87 87),Z914,Z914⟩,⟨(R u53 Z1874 53),(R Z5667 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2918 57),(R Z6546 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z4275 u106 106),(R (R Z7737 u30 30) u46 46),(R (R Z330 u87 87) u103 103)⟩,⟨(R u32 Z1193 32),(R Z5200 u87 87),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2150,Z5795,Z2150,Z2150⟩,⟨Z3206,Z6793,Z3206,Z3206⟩⟩,⟨⟨Z535,Z4596,Z535,Z535⟩,⟨(R Z1391 u123 123),(R Z5317 u106 106),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u47 Z2409 47),(R Z6100 u64 64),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3470,Z7056,Z3470,Z3470⟩⟩,⟨⟨(R u78 Z691 78),(R Z4945 u15 15),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5464 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z6336 u46 46),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3674,(R Z7356 u30 30),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4092 u15 15),(R Z7587 u64 64),(R u68 Z163 68)⟩,⟨(R Z969 u87 87),(R Z5095 u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1940,Z5701,Z1940,Z1940⟩,⟨(R u121 Z2943 121),(R Z6594 u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4346,Z7769,(R u68 Z366 68)⟩,⟨(R u121 Z1276 121),(R (R Z5224 u87 87) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2217,Z5831,Z2217,Z2217⟩,⟨(R u124 Z3302 124),(R Z6854 u116 116),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4669,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1441 u96 96),Z5362,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2495,(R Z6166 u64 64),Z2495,Z2495⟩,⟨Z3506,(R Z7114 u46 46),Z3506,Z3506⟩⟩,⟨⟨Z734,(R Z4972 u15 15),Z734,Z734⟩,⟨Z1723,Z5489,Z1723,Z1723⟩,⟨(R u117 Z2743 117),(R Z6398 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3733,(R Z7424 u30 30),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3753,(R Z7433 u64 64),(R u1 Z7 1)⟩,⟨Z743,(R (R Z4991 u15 15) u103 103),Z743,Z743⟩,⟨Z1735,Z5502,Z1735,Z1735⟩,⟨(R u117 Z2749 117),Z6414,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4102 u15 15),Z7597,(R u68 Z168 68)⟩,⟨(R u4 Z980 4),(R Z5109 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1954,(R (R Z5715 u103 103) u106 106),Z1954,Z1954⟩,⟨(R u57 Z2952 57),(R Z6622 u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4380 u103 103),(R Z7783 u46 46),(R u68 Z377 68)⟩,⟨Z1288,(R Z5229 u87 87),Z1288,Z1288⟩,⟨(R (R Z2238 u111 111) u123 123),Z5846,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3319,(R (R Z6880 u46 46) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z581 68),Z4686,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1472 u30 30),(R Z5372 u103 103),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2500,Z6186,Z2500,Z2500⟩,⟨Z3534,(R Z7124 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3799,(R Z7460 u64 64),(R u65 Z24 65)⟩,⟨Z791,(R (R Z5013 u15 15) u106 106),Z791,Z791⟩,⟨Z1791,(R Z5542 u106 106),Z1791,Z1791⟩,⟨(R u117 Z2787 117),Z6470,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4170 u86 86),(R Z7659 u64 64),(R u65 Z208 65)⟩,⟨(R u53 Z1030 53),(R (R Z5148 u86 86) u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u47 Z1986 47),(R Z5737 u103 103),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z3015 57),(R Z6672 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4511,(R Z7823 u46 46),(R u65 Z428 65)⟩,⟨Z1330,(R (R Z5263 u87 87) u103 103),Z1330,Z1330⟩,⟨(R u124 Z2285 124),Z5978,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3375,(R Z6972 u30 30),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4906 u15 15) u86 86),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u78 Z1536 78),Z5401,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2576,(R Z6254 u30 30),Z2576,Z2576⟩,⟨Z3586,(R Z7192 u30 30),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3866,Z7505,(R u68 (R u65 Z62 65) 68)⟩,⟨Z869,(R Z5036 u15 15),Z869,Z869⟩,⟨(R u4 Z1836 4),Z5579,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2901 120),(R Z6520 u46 46),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4224 u87 87),(R Z7704 u64 64),(R Z277 u86 86)⟩,⟨Z1135,(R Z5172 u86 86),Z1135,Z1135⟩,⟨(R u57 Z2086 57),(R Z5768 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6734,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4559 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1364,(R Z5290 u87 87),Z1364,Z1364⟩,⟨(R u78 Z2383 78),Z6050,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3424,(R Z7030 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4928 u15 15) u87 87),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1595,Z5446,Z1595,Z1595⟩,⟨Z2658,(R Z6310 u30 30),Z2658,Z2658⟩,⟨Z3633,(R (R Z7289 u46 46) u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3967,(R Z7548 u46 46),(R u4 Z152 4)⟩,⟨Z935,(R (R Z5071 u86 86) u87 87),Z935,Z935⟩,⟨(R u117 Z1903 117),Z5674,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2927 57),(R (R Z6554 u30 30) u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4293,(R Z7749 u30 30),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),(R Z5207 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2161 u46 46),Z5806,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3233 u64 64),(R Z6804 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z544,Z4620,Z544,Z544⟩,⟨(R u32 Z1399 32),Z5325,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u47 (R Z2426 u15 15) 47),Z6122,(R u47 (R Z2426 u15 15) 47),(R u47 (R Z2426 u15 15) 47)⟩,⟨Z3481,Z7073,Z3481,Z3481⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4955 u15 15) u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u1 Z1663 1),(R Z5472 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2726 53),Z6350,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3692,(R Z7368 u116 116),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3763,(R Z7443 u64 64),(R u1 Z11 1)⟩,⟨(R Z753 u111 111),(R Z4995 u15 15),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1750,Z5523,Z1750,Z1750⟩,⟨Z2753,Z6428,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4122 u86 86) u87 87),(R Z7633 u30 30),(R u68 Z172 68)⟩,⟨(R u4 Z987 4),(R Z5129 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1965,(R Z5719 u103 103),Z1965,Z1965⟩,⟨(R u57 Z2956 57),Z6634,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z387,Z4396,Z7797,Z387⟩,⟨(R Z1311 u30 30),(R (R Z5247 u87 87) u103 103),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2242,Z5868,Z2242,Z2242⟩,⟨Z3331,Z6904,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z589 68),Z4692,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1476,(R Z5376 u106 106),Z1476,Z1476⟩,⟨(R Z2505 u111 111),(R Z6196 u30 30),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3540,(R (R Z7133 u30 30) u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R Z7478 u64 64),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R (R Z5020 u15 15) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u103 103),(R Z5550 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2819 53),(R Z6489 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4187 u86 86),(R Z7672 u64 64),(R u65 Z218 65)⟩,⟨(R u53 Z1043 53),(R (R Z5152 u86 86) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2032,(R Z5745 u103 103),Z2032,Z2032⟩,⟨(R u124 Z3097 124),(R Z6686 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z440,(R Z4520 u103 103),(R Z7835 u116 116),Z440⟩,⟨Z1337,(R (R Z5269 u87 87) u106 106),Z1337,Z1337⟩,⟨(R u47 Z2310 47),(R Z5990 u30 30),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3384,(R Z6995 u30 30),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4913 u15 15) u86 86),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1554 32),Z5411,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2605,Z6272,Z2605,Z2605⟩,⟨Z3593,(R Z7226 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3875,(R Z7512 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨Z885,(R Z5042 u15 15),Z885,Z885⟩,⟨(R u68 Z1851 68),(R Z5656 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R Z2908 u116 116) 120),(R Z6534 u30 30),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4234 u87 87),(R (R Z7728 u46 46) u116 116),(R Z303 u15 15)⟩,⟨Z1150,(R Z5181 u86 86),Z1150,Z1150⟩,⟨(R u121 Z2123 121),(R Z5774 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6754 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z520,(R Z4569 u106 106),Z520,Z520⟩,⟨Z1372,(R Z5296 u87 87),Z1372,Z1372⟩,⟨(R u78 Z2394 78),Z6066,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3430,(R Z7043 u30 30),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4935 u15 15) u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1602 u96 96),(R (R Z5454 u103 103) u106 106),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2665 u123 123),Z6322,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3641,Z7302,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4058 u15 15),(R (R Z7563 u46 46) u64 64),(R u4 Z156 4)⟩,⟨Z942,(R Z5081 u86 86),Z942,Z942⟩,⟨(R u117 Z1917 117),Z5680,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2932 121),(R (R Z6565 u30 30) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4309,(R (R Z7757 u30 30) u116 116),(R u4 Z346 4)⟩,⟨(R u57 Z1253 57),(R (R Z5212 u87 87) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u47 Z2195 47),Z5817,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z6828 u64 64),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R u4 Z551 4),Z4645,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1422,Z5339,Z1422,Z1422⟩,⟨(R u47 Z2463 47),Z6138,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3493,(R Z7081 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u78 Z700 78),(R Z4964 u15 15),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1694 65),Z5480,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2736 53),(R Z6362 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3712,Z7398,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R Z7447 u30 30),(R u1 Z15 1)⟩,⟨(R Z757 u111 111),(R (R Z5003 u15 15) u103 103),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1763 u106 106),Z5531,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2761 53),(R Z6446 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4150 u86 86) u106 106),(R Z7644 u30 30),(R u1 Z176 1)⟩,⟨(R u68 Z1002 68),(R Z5137 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1972,(R Z5725 u103 103),Z1972,Z1972⟩,⟨(R u121 Z2977 121),(R Z6650 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4420,(R Z7806 u116 116),(R u1 Z398 1)⟩,⟨Z1316,(R Z5251 u87 87),Z1316,Z1316⟩,⟨Z2264,Z5935,Z2264,Z2264⟩,⟨Z3351,Z6934,Z3351,Z3351⟩⟩,⟨⟨Z599,Z4706,Z599,Z599⟩,⟨Z1490,Z5385,Z1490,Z1490⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6212,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3566,(R Z7151 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R (R Z7485 u46 46) u64 64),(R u65 Z32 65)⟩,⟨Z833,(R Z5024 u15 15),Z833,Z833⟩,⟨Z1818,Z5559,Z1818,Z1818⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6493 u30 30),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z232,(R Z4194 u87 87),(R Z7678 u46 46),Z232⟩,⟨Z1082,(R Z5159 u86 86),Z1082,Z1082⟩,⟨(R Z2056 u56 56),(R Z5755 u106 106),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u124 (R (R Z3102 u116 116) u123 123) 124),(R (R Z6700 u46 46) u64 64),(R u124 (R (R Z3102 u116 116) u123 123) 124),(R u124 (R (R Z3102 u116 116) u123 123) 124)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4546 u103 103),(R (R Z7845 u46 46) u64 64),(R Z462 u14 14)⟩,⟨Z1341,(R (R Z5276 u87 87) u106 106),Z1341,Z1341⟩,⟨Z2339,Z6002,Z2339,Z2339⟩,⟨Z3390,Z7002,Z3390,Z3390⟩⟩,⟨⟨Z637,(R (R Z4919 u15 15) u86 86),Z637,Z637⟩,⟨(R u32 Z1560 32),Z5422,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2609 u116 116),(R Z6286 u116 116),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3613,(R Z7248 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3879,(R Z7522 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨Z905,(R Z5050 u15 15),Z905,Z905⟩,⟨(R u68 Z1862 68),(R Z5664 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2914 57),(R Z6540 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z309,Z4256,(R Z7734 u30 30),Z309⟩,⟨Z1182,(R Z5193 u87 87),Z1182,Z1182⟩,⟨(R Z2131 u106 106),(R Z5788 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z6787,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z529,Z4590,Z529,Z529⟩,⟨Z1384,(R Z5302 u87 87),Z1384,Z1384⟩,⟨(R u47 Z2404 47),(R Z6086 u46 46),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3446,(R Z7052 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4942 u15 15) u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1612 32),(R Z5458 u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2689 u56 56),Z6330,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3647,(R Z7342 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4080 u15 15) u103 103),(R Z7576 u116 116),(R u68 Z160 68)⟩,⟨(R Z966 u87 87),(R Z5088 u86 86),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1928,Z5691,Z1928,Z1928⟩,⟨(R u121 Z2940 121),Z6570,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4326 u103 103),(R (R Z7762 u30 30) u64 64),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),(R Z5220 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2207 47),Z5823,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u124 Z3296 124),(R Z6843 u30 30),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4652,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 Z1430 124),Z5355,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2492,(R Z6154 u46 46),Z2492,Z2492⟩,⟨Z3501,(R Z7093 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4969 u15 15) u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1706,Z5486,Z1706,Z1706⟩,⟨(R u117 Z2740 117),Z6382,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3727,(R Z7410 u64 64),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R (R Z7452 u30 30) u64 64),(R u65 Z20 65)⟩,⟨(R (R Z780 u14 14) u15 15),(R (R Z5007 u15 15) u103 103),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1787,(R Z5535 u103 103),Z1787,Z1787⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6456 u30 30),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4163 u86 86),(R (R Z7648 u30 30) u46 46),(R u1 Z186 1)⟩,⟨(R u68 Z1013 68),(R (R Z5141 u86 86) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1976,(R Z5731 u103 103),Z1976,Z1976⟩,⟨(R u57 Z3011 57),(R Z6660 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4484,(R (R Z7817 u64 64) u116 116),(R u65 Z421 65)⟩,⟨Z1325,(R (R Z5259 u87 87) u103 103),Z1325,Z1325⟩,⟨(R u124 Z2274 124),Z5966,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3357,(R Z6958 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4731,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1498,Z5391,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6234,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3574,(R (R Z7169 u46 46) u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3839,(R Z7499 u116 116),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z849 65),(R Z5030 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1828 4),Z5567,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2894 120),Z6506,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4206 u87 87),(R (R Z7687 u64 64) u116 116),(R Z250 u14 14)⟩,⟨(R Z1100 u30 30),(R Z5165 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u120 Z2073 120),(R Z5762 u106 106),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6719,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4551 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1349,(R Z5283 u87 87),Z1349,Z1349⟩,⟨Z2346,(R Z6014 u46 46),Z2346,Z2346⟩,⟨Z3417,(R Z7018 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z641,(R (R Z4923 u15 15) u87 87),Z641,Z641⟩,⟨Z1568,Z5430,Z1568,Z1568⟩,⟨Z2622,Z6302,Z2622,Z2622⟩,⟨Z3619,(R (R Z7256 u30 30) u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3883,(R Z7535 u46 46),(R u4 Z145 4)⟩,⟨(R Z915 u86 86),(R (R (R Z5062 u86 86) u87 87) u103 103),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u53 Z1879 53),(R Z5670 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2920 57),(R Z6548 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),Z4278,(R (R Z7739 u30 30) u116 116),(R (R Z332 u87 87) u103 103)⟩,⟨(R u32 Z1196 32),(R Z5201 u87 87),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2151,Z5796,Z2151,Z2151⟩,⟨Z3207,(R Z6796 u30 30),Z3207,Z3207⟩⟩,⟨⟨Z538,Z4598,Z538,Z538⟩,⟨(R Z1393 u123 123),Z5318,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u47 Z2412 47),Z6110,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3471,Z7057,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z692 78),(R Z4947 u15 15),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5465 u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z6342 u116 116),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3675,(R Z7357 u30 30),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4094 u15 15),(R Z7588 u30 30),(R u68 Z164 68)⟩,⟨Z970,(R Z5096 u86 86),Z970,Z970⟩,⟨(R Z1945 u46 46),Z5707,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2944 121),Z6602,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4350,(R Z7772 u46 46),(R u68 Z367 68)⟩,⟨(R u121 Z1277 121),(R (R Z5225 u87 87) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,Z5837,Z2219,Z2219⟩,⟨(R u120 Z3304 120),Z6857,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u4 Z566 4),Z4670,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,(R (R Z5363 u103 103) u106 106),Z1447,Z1447⟩,⟨Z2496,Z6174,Z2496,Z2496⟩,⟨Z3527,(R Z7117 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z736,(R Z4973 u15 15),Z736,Z736⟩,⟨Z1724,Z5492,Z1724,Z1724⟩,⟨(R u117 Z2744 117),Z6402,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3735,Z7428,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R Z7434 u30 30),(R u1 Z8 1)⟩,⟨Z745,(R (R Z4992 u15 15) u106 106),Z745,Z745⟩,⟨Z1736,Z5508,Z1736,Z1736⟩,⟨(R u117 Z2750 117),Z6418,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4104 u15 15),(R Z7604 u64 64),(R u68 Z169 68)⟩,⟨(R u4 Z982 4),(R Z5114 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1955,(R (R Z5716 u103 103) u106 106),Z1955,Z1955⟩,⟨(R u57 Z2953 57),(R Z6626 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4382 u106 106),(R Z7787 u46 46),(R u68 Z378 68)⟩,⟨Z1296,(R Z5230 u87 87),Z1296,Z1296⟩,⟨(R Z2239 u123 123),Z5852,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3321,Z6885,Z3321,Z3321⟩⟩,⟨⟨(R u68 Z583 68),Z4689,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1473,(R Z5373 u106 106),Z1473,Z1473⟩,⟨(R Z2501 u111 111),Z6190,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3536,(R Z7128 u30 30),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3800,(R Z7464 u46 46),(R u65 Z25 65)⟩,⟨(R u78 Z799 78),(R (R Z5014 u15 15) u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1799,(R Z5543 u106 106),Z1799,Z1799⟩,⟨Z2806,Z6474,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z212 65),(R Z4182 u86 86),Z7662,(R u65 Z212 65)⟩,⟨(R u53 Z1032 53),(R (R Z5149 u86 86) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u47 Z1992 47),(R Z5738 u103 103),(R u47 Z1992 47),(R u47 Z1992 47)⟩,⟨(R u124 Z3090 124),(R Z6674 u46 46),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u65 Z430 65),Z4512,(R Z7825 u116 116),(R u65 Z430 65)⟩,⟨Z1331,(R (R Z5266 u87 87) u103 103),Z1331,Z1331⟩,⟨(R u124 Z2287 124),Z5982,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3376,(R Z6981 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z628 78),(R (R (R Z4910 u15 15) u86 86) u103 103),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u78 Z1545 78),Z5402,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2581,(R Z6256 u30 30),Z2581,Z2581⟩,⟨Z3587,Z7197,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3868,(R Z7508 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z875,(R Z5037 u15 15),Z875,Z875⟩,⟨(R u4 Z1837 4),Z5580,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2905 120),(R Z6526 u116 116),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z281,(R Z4230 u87 87),(R Z7708 u46 46),Z281⟩,⟨Z1137,(R Z5173 u86 86),Z1137,Z1137⟩,⟨(R u57 Z2089 57),(R Z5769 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6738 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4564 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1368,(R Z5291 u87 87),Z1368,Z1368⟩,⟨(R u78 Z2384 78),Z6054,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3425,(R (R Z7033 u46 46) u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4930 u15 15) u87 87),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1598,Z5447,Z1598,Z1598⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z6312 u30 30),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3635,Z7296,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3971,(R Z7557 u46 46),(R u4 Z153 4)⟩,⟨Z938,(R (R Z5072 u86 86) u87 87),Z938,Z938⟩,⟨(R u117 Z1905 117),Z5675,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2928 57),(R (R Z6556 u30 30) u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4294,(R (R Z7753 u30 30) u64 64),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),(R Z5208 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2162 u46 46),Z5809,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3258 u111 111) u123 123),(R Z6819 u30 30),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨Z545,Z4624,Z545,Z545⟩,⟨(R u32 Z1405 32),Z5326,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2454,(R Z6129 u30 30),Z2454,Z2454⟩,⟨Z3488,Z7076,Z3488,Z3488⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4956 u15 15) u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1680,Z5475,Z1680,Z1680⟩,⟨(R u53 Z2729 53),Z6354,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3696,(R Z7376 u64 64),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R Z7444 u30 30),(R u1 Z12 1)⟩,⟨(R Z754 u111 111),(R Z5000 u15 15),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1760 u106 106),Z5524,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2758 53),Z6430,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4124 u86 86) u87 87),(R Z7641 u116 116),(R u68 Z173 68)⟩,⟨(R u4 Z989 4),(R Z5130 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1966,(R Z5720 u103 103),Z1966,Z1966⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6638 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4398,(R Z7801 u116 116),(R u1 Z389 1)⟩,⟨(R Z1313 u30 30),(R (R Z5248 u87 87) u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2243,Z5903,Z2243,Z2243⟩,⟨Z3337,(R Z6916 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z590 68),Z4701,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1478,(R Z5381 u106 106),Z1478,Z1478⟩,⟨Z2506,Z6202,Z2506,Z2506⟩,⟨Z3550,(R (R Z7136 u30 30) u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3808,(R Z7479 u46 46),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R Z5021 u15 15),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1815,Z5552,Z1815,Z1815⟩,⟨(R u53 Z2820 53),(R Z6490 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4188 u86 86),Z7673,(R u65 Z219 65)⟩,⟨(R u117 Z1067 117),(R (R Z5156 u86 86) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2052,(R Z5746 u103 103),Z2052,Z2052⟩,⟨(R u124 (R (R Z3099 u116 116) u123 123) 124),(R (R Z6694 u46 46) u116 116),(R u124 (R (R Z3099 u116 116) u123 123) 124),(R u124 (R (R Z3099 u116 116) u123 123) 124)⟩⟩,⟨⟨Z450,(R Z4521 u103 103),(R Z7836 u64 64),Z450⟩,⟨Z1338,(R (R Z5270 u87 87) u106 106),Z1338,Z1338⟩,⟨(R Z2320 u46 46),(R Z5992 u30 30),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3385,(R Z6996 u30 30),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4914 u15 15) u86 86),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1555 32),Z5417,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2606,Z6274,Z2606,Z2606⟩,⟨Z3594,(R Z7228 u30 30),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3876,(R Z7518 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z888,(R Z5045 u15 15),Z888,Z888⟩,⟨(R u68 Z1853 68),(R Z5661 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2909 120),(R Z6536 u30 30),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z304,(R Z4246 u87 87),(R (R Z7729 u46 46) u64 64),Z304⟩,⟨Z1151,(R Z5182 u86 86),Z1151,Z1151⟩,⟨(R u121 Z2125 121),(R Z5778 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z6779,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z523,(R Z4582 u106 106),Z523,Z523⟩,⟨Z1373,(R Z5297 u87 87),Z1373,Z1373⟩,⟨(R Z2395 u106 106),Z6070,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3441,Z7044,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4936 u15 15) u87 87),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5455 u103 103),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2669,Z6324,Z2669,Z2669⟩,⟨Z3642,(R Z7306 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4073 u15 15),Z7567,(R u4 Z157 4)⟩,⟨Z952,(R Z5082 u86 86),Z952,Z952⟩,⟨(R Z1919 u103 103),Z5685,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2933 121),(R (R Z6566 u30 30) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4310,(R (R Z7758 u30 30) u64 64),(R u4 Z347 4)⟩,⟨(R u57 Z1254 57),(R Z5214 u87 87),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u47 Z2196 47),Z5818,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u124 Z3291 124),(R Z6835 u46 46),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4647,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1423,(R Z5352 u103 103),Z1423,Z1423⟩,⟨Z2472,Z6146,Z2472,Z2472⟩,⟨Z3495,Z7082,Z3495,Z3495⟩⟩,⟨⟨(R u78 Z701 78),(R Z4965 u15 15),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u65 Z1698 65),Z5481,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2737 117),Z6370,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3713,(R Z7401 u30 30),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R Z7448 u30 30),(R u1 Z16 1)⟩,⟨Z758,(R (R Z5004 u15 15) u103 103),Z758,Z758⟩,⟨(R Z1764 u106 106),(R (R Z5532 u103 103) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2762 53),Z6450,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4154 u86 86),(R Z7645 u30 30),(R u1 Z180 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z5138 u86 86) u103 103) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1973,(R Z5726 u103 103),Z1973,Z1973⟩,⟨(R u121 Z2979 121),Z6654,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4474 u106 106),(R Z7810 u116 116),(R u1 Z404 1)⟩,⟨Z1317,(R Z5256 u87 87),Z1317,Z1317⟩,⟨(R Z2266 u60 60),Z5954,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3352,(R Z6936 u30 30),Z3352,Z3352⟩⟩,⟨⟨Z618,Z4707,Z618,Z618⟩,⟨Z1495,Z5388,Z1495,Z1495⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6214,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3568,Z7158,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,Z7489,(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R Z5027 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),Z5560,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6494 u30 30),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z238,(R Z4196 u87 87),(R Z7680 u116 116),Z238⟩,⟨Z1088,(R Z5160 u86 86),Z1088,Z1088⟩,⟨(R u120 Z2068 120),(R Z5759 u106 106),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u124 (R (R Z3103 u116 116) u123 123) 124),(R (R Z6710 u64 64) u116 116),(R u124 (R (R Z3103 u116 116) u123 123) 124),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩⟩,⟨⟨Z464,(R Z4548 u103 103),(R (R (R Z7851 u46 46) u64 64) u116 116),Z464⟩,⟨Z1346,(R Z5277 u87 87),Z1346,Z1346⟩,⟨(R Z2342 u111 111),Z6006,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3412,Z7003,Z3412,Z3412⟩⟩,⟨⟨Z638,(R (R Z4920 u15 15) u86 86),Z638,Z638⟩,⟨(R u32 Z1562 32),Z5423,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2610 u116 116),(R Z6290 u64 64),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3614,(R Z7250 u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3880,(R Z7523 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z911 u86 86),(R Z5056 u15 15),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1865 u116 116),(R Z5665 u106 106),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2916 57),(R Z6541 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z328 u87 87),Z4258,(R Z7735 u30 30),(R Z328 u87 87)⟩,⟨Z1183,(R (R Z5197 u87 87) u103 103),Z1183,Z1183⟩,⟨Z2138,Z5789,Z2138,Z2138⟩,⟨Z3200,(R Z6789 u46 46),Z3200,Z3200⟩⟩,⟨⟨Z531,Z4592,Z531,Z531⟩,⟨(R Z1389 u123 123),(R Z5306 u87 87),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u47 Z2406 47),(R Z6088 u46 46),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3447,Z7053,Z3447,Z3447⟩⟩,⟨⟨(R u78 Z689 78),(R Z4943 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1614 32),(R Z5462 u103 103),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2690 u60 60),Z6332,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3649,Z7348,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4088 u15 15),(R Z7577 u64 64),(R u68 Z161 68)⟩,⟨Z967,(R (R Z5091 u86 86) u103 103),Z967,Z967⟩,⟨Z1931,Z5692,Z1931,Z1931⟩,⟨(R u121 Z2941 121),Z6578,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4330 u106 106),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R Z5221 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u47 Z2208 47),Z5826,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨(R u120 Z3298 120),(R (R Z6847 u30 30) u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u4 Z561 4),Z4666,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 Z1435 124),Z5356,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2493,(R Z6156 u46 46),Z2493,Z2493⟩,⟨Z3503,(R Z7106 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z732,(R Z4970 u15 15),Z732,Z732⟩,⟨Z1712,Z5487,Z1712,Z1712⟩,⟨(R u117 Z2741 117),(R Z6386 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3729,(R Z7413 u30 30),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,Z7455,(R u65 Z21 65)⟩,⟨(R u78 Z785 78),(R (R Z5010 u15 15) u103 103),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1788,(R Z5537 u103 103),Z1788,Z1788⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6458,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4166 u86 86),(R (R Z7650 u30 30) u116 116),(R u65 Z202 65)⟩,⟨(R Z1018 u116 116),(R (R Z5142 u86 86) u103 103),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u47 Z1982 47),(R Z5732 u103 103),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z3012 57),(R Z6666 u116 116),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4488,(R Z7819 u46 46),(R u65 Z422 65)⟩,⟨Z1326,(R (R Z5260 u87 87) u103 103),Z1326,Z1326⟩,⟨Z2275,Z5970,Z2275,Z2275⟩,⟨Z3359,(R Z6961 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4732,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1499,Z5392,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6236,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3575,Z7173,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3841,(R Z7500 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z854 65),(R Z5031 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1831 4),Z5570,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2895 120),Z6510,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4210 u87 87) u103 103),(R Z7688 u30 30),(R Z254 u14 14)⟩,⟨(R Z1101 u30 30),(R Z5166 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 Z2076 120),(R Z5763 u106 106),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6721 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4552 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1358,(R Z5284 u87 87),Z1358,Z1358⟩,⟨(R Z2347 u111 111),(R Z6016 u46 46),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3418,(R Z7021 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z644,(R (R Z4925 u15 15) u87 87),Z644,Z644⟩,⟨Z1571,(R Z5443 u103 103),Z1571,Z1571⟩,⟨Z2623,Z6306,Z2623,Z2623⟩,⟨Z3620,(R Z7261 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3884,Z7540,(R u4 Z146 4)⟩,⟨(R Z916 u86 86),(R (R Z5065 u86 86) u87 87),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u53 Z1881 53),(R Z5671 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u57 Z2921 57),(R Z6549 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),Z4290,(R (R Z7740 u30 30) u64 64),(R (R Z333 u87 87) u103 103)⟩,⟨(R Z1205 u56 56),(R Z5202 u87 87),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2156,Z5800,Z2156,Z2156⟩,⟨Z3208,Z6798,Z3208,Z3208⟩⟩,⟨⟨Z540,Z4600,Z540,Z540⟩,⟨Z1394,Z5319,Z1394,Z1394⟩,⟨(R u47 Z2413 47),Z6112,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3472,(R Z7058 u30 30),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z693 78),(R Z4950 u15 15),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5466 u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2722 53),(R Z6344 u116 116),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3677,(R (R Z7358 u30 30) u46 46),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4096 u15 15),(R Z7592 u30 30),(R u68 Z165 68)⟩,⟨(R u4 Z973 4),(R Z5101 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1948 u46 46),(R (R Z5709 u103 103) u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u121 Z2945 121) u123 123),Z6606,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u68 Z371 68),Z4362,Z7776,(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R Z5226 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z5841,Z2224,Z2224⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z6872 u116 116),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4671,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1469 u30 30),(R Z5365 u103 103),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2497,Z6176,Z2497,Z2497⟩,⟨Z3528,Z7120,Z3528,Z3528⟩⟩,⟨⟨Z737,(R Z4974 u15 15),Z737,Z737⟩,⟨Z1726,Z5493,Z1726,Z1726⟩,⟨(R u117 Z2745 117),Z6406,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3738,Z7429,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,Z7439,(R u1 Z9 1)⟩,⟨Z748,(R Z4993 u15 15),Z748,Z748⟩,⟨Z1738,(R Z5521 u103 103),Z1738,Z1738⟩,⟨(R u117 Z2751 117),Z6422,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4118 u15 15),(R Z7611 u64 64),(R u68 Z170 68)⟩,⟨(R u4 Z984 4),(R (R Z5127 u86 86) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1961,(R Z5717 u103 103),Z1961,Z1961⟩,⟨(R u57 Z2954 57),Z6630,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4388,(R Z7790 u64 64),(R u68 Z379 68)⟩,⟨Z1302,(R Z5233 u87 87),Z1302,Z1302⟩,⟨(R (R Z2240 u111 111) u123 123),Z5856,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3323,Z6890,Z3323,Z3323⟩⟩,⟨⟨(R u68 Z586 68),Z4690,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1474,(R Z5374 u106 106),Z1474,Z1474⟩,⟨(R Z2503 u111 111),(R Z6193 u30 30),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3538,(R Z7131 u30 30),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,(R Z7467 u64 64),(R u65 Z26 65)⟩,⟨(R Z809 u96 96),(R (R Z5015 u15 15) u106 106),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1805,(R Z5544 u106 106),Z1805,Z1805⟩,⟨(R u53 Z2817 53),(R Z6478 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4185 u86 86),(R Z7663 u46 46),(R u65 Z213 65)⟩,⟨(R u53 Z1038 53),(R (R Z5150 u86 86) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u47 Z1995 47),(R Z5741 u103 103),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u124 Z3091 124),(R Z6676 u46 46),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4516 u103 103) u106 106),(R (R Z7829 u46 46) u64 64),(R u65 Z431 65)⟩,⟨Z1335,(R (R Z5267 u87 87) u103 103),Z1335,Z1335⟩,⟨(R Z2290 u106 106),Z5986,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3380,(R Z6991 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4911 u15 15) u86 86) u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5407,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2582,Z6262,Z2582,Z2582⟩,⟨Z3589,(R Z7211 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3873,(R Z7510 u116 116),(R u68 (R u65 Z64 65) 68)⟩,⟨Z879,(R Z5040 u15 15),Z879,Z879⟩,⟨(R u4 Z1838 4),Z5586,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R Z2906 u116 116) 120),(R Z6530 u64 64),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨Z297,(R Z4232 u87 87),(R Z7711 u64 64),Z297⟩,⟨Z1139,(R Z5176 u86 86),Z1139,Z1139⟩,⟨(R u57 Z2095 57),(R Z5772 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3158,Z6740,Z3158,Z3158⟩⟩,⟨⟨Z517,(R Z4566 u106 106),Z517,Z517⟩,⟨Z1369,(R Z5292 u87 87),Z1369,Z1369⟩,⟨(R u78 Z2389 78),(R Z6061 u30 30),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3427,(R (R Z7036 u64 64) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4931 u15 15) u87 87),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5449,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R (R Z2661 u116 116) u123 123),Z6314,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3637,(R Z7297 u30 30),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4054 u15 15) u87 87),(R Z7559 u116 116),(R u4 Z154 4)⟩,⟨Z940,(R Z5076 u86 86),Z940,Z940⟩,⟨(R u117 Z1907 117),Z5678,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2929 57),(R (R Z6561 u30 30) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4296,(R Z7754 u30 30),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),(R Z5210 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z5810,Z2189,Z2189⟩,⟨(R Z3259 u123 123),Z6823,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z546,Z4629,Z546,Z546⟩,⟨(R u32 Z1406 32),(R Z5329 u103 103),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u47 Z2459 47),(R Z6130 u30 30),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3489,Z7077,Z3489,Z3489⟩⟩,⟨⟨(R u78 Z698 78),(R Z4958 u15 15),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u65 Z1689 65),Z5476,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2732 53),Z6358,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3707,(R Z7391 u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R Z7445 u30 30),(R u1 Z13 1)⟩,⟨(R Z755 u111 111),(R Z5001 u15 15),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1761,Z5525,Z1761,Z1761⟩,⟨(R u53 Z2759 53),(R Z6434 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4126 u86 86),(R Z7642 u64 64),(R u68 Z174 68)⟩,⟨(R u4 Z990 4),(R Z5131 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1968,(R Z5723 u103 103),Z1968,Z1968⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6640 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u1 Z392 1),Z4414,(R Z7802 u64 64),(R u1 Z392 1)⟩,⟨(R Z1314 u30 30),(R Z5249 u87 87),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2253,(R Z5914 u30 30),Z2253,Z2253⟩,⟨Z3339,(R Z6931 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z592 68),Z4702,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1479,Z5382,Z1479,Z1479⟩,⟨Z2507,Z6206,Z2507,Z2507⟩,⟨Z3563,Z7140,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3809,(R Z7482 u64 64),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R Z5022 u15 15),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u103 103),Z5554,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2821 53),(R Z6491 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z225,(R Z4190 u87 87),(R Z7674 u46 46),Z225⟩,⟨(R u117 Z1069 117),(R Z5157 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2053 u56 56),(R Z5752 u103 103),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u124 (R (R Z3100 u116 116) u123 123) 124),(R (R Z6696 u46 46) u116 116),(R u124 (R (R Z3100 u116 116) u123 123) 124),(R u124 (R (R Z3100 u116 116) u123 123) 124)⟩⟩,⟨⟨Z456,(R Z4524 u103 103),(R (R Z7839 u46 46) u64 64),Z456⟩,⟨Z1339,(R (R Z5272 u87 87) u106 106),Z1339,Z1339⟩,⟨Z2326,Z5994,Z2326,Z2326⟩,⟨Z3386,(R (R Z6997 u30 30) u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4915 u15 15) u86 86),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1557 32),(R Z5420 u103 103),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2607 u116 116),(R Z6278 u46 46),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3595,(R Z7237 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3877,(R Z7520 u116 116),(R u4 (R u1 Z91 1) 4)⟩,⟨Z892,(R Z5046 u15 15),Z892,Z892⟩,⟨(R u68 Z1857 68),(R Z5662 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R Z2910 u116 116) 120),(R Z6537 u30 30),(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4250 u87 87),(R (R Z7732 u64 64) u116 116),(R Z306 u15 15)⟩,⟨Z1153,(R Z5186 u86 86),Z1153,Z1153⟩,⟨(R u121 Z2126 121),(R Z5781 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z6781,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z525,(R Z4586 u106 106),Z525,Z525⟩,⟨Z1375,(R Z5298 u87 87),Z1375,Z1375⟩,⟨(R u47 Z2402 47),Z6078,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3443,Z7048,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z686 78),(R Z4938 u15 15),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5456 u103 103),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2670,Z6326,Z2670,Z2670⟩,⟨Z3644,(R Z7316 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4075 u15 15),(R Z7568 u30 30),(R u4 Z158 4)⟩,⟨Z958,(R Z5086 u86 86),Z958,Z958⟩,⟨Z1924,Z5686,Z1924,Z1924⟩,⟨(R u121 Z2934 121),(R (R Z6567 u30 30) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4311,(R (R Z7759 u30 30) u46 46),(R u4 Z351 4)⟩,⟨(R u121 Z1265 121),(R Z5215 u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,Z5821,Z2198,Z2198⟩,⟨(R u120 Z3292 120),(R Z6839 u30 30),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u4 Z555 4),Z4648,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1424 124),(R Z5353 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6148,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3498,Z7087,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z702 78),(R Z4967 u15 15),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1700 65),Z5482,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2738 117),Z6374,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3725,(R Z7407 u46 46),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,(R (R Z7449 u30 30) u46 46),(R u1 Z17 1)⟩,⟨(R u32 Z777 32),(R (R Z5005 u15 15) u103 103),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1770,(R Z5533 u103 103),Z1770,Z1770⟩,⟨(R u53 Z2763 53),(R Z6453 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4156 u86 86),(R Z7646 u30 30),(R u1 Z181 1)⟩,⟨(R u68 Z1008 68),(R (R Z5139 u86 86) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1974,(R Z5727 u103 103),Z1974,Z1974⟩,⟨(R u121 Z2981 121),Z6656,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4478,(R (R Z7813 u46 46) u116 116),(R u65 Z415 65)⟩,⟨Z1319,(R Z5257 u87 87),Z1319,Z1319⟩,⟨(R Z2267 u60 60),Z5958,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3353,(R Z6945 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z619,Z4708,Z619,Z619⟩,⟨Z1496,Z5389,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6218 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3569,(R Z7163 u46 46),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,Z7492,(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R Z5028 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1825 4),Z5561,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2843 117),Z6498,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z244,(R Z4198 u87 87),(R Z7681 u64 64),Z244⟩,⟨Z1095,(R Z5163 u86 86),Z1095,Z1095⟩,⟨(R u120 Z2070 120),(R Z5760 u106 106),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6716,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4549 u103 103),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1347,(R Z5278 u87 87),Z1347,Z1347⟩,⟨(R Z2344 u111 111),Z6008,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3413,(R Z7005 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z639,(R (R Z4921 u15 15) u87 87),Z639,Z639⟩,⟨Z1564,Z5424,Z1564,Z1564⟩,⟨Z2611,Z6294,Z2611,Z2611⟩,⟨Z3615,(R Z7251 u30 30),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3881,(R Z7526 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z913 u86 86),(R (R Z5058 u86 86) u87 87),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1871,(R Z5666 u106 106),Z1871,Z1871⟩,⟨(R u57 Z2917 57),(R Z6545 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4274 u106 106),(R Z7736 u30 30),(R Z329 u103 103)⟩,⟨(R u32 Z1184 32),(R (R Z5198 u87 87) u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2145,Z5794,Z2145,Z2145⟩,⟨Z3205,(R Z6792 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z532,Z4594,Z532,Z532⟩,⟨(R Z1390 u123 123),(R Z5312 u87 87),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u47 Z2407 47),(R Z6098 u64 64),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3469,Z7055,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z690 78),(R Z4944 u15 15),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1623 32),(R Z5463 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z6334 u46 46),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨Z3651,(R Z7353 u30 30),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4090 u15 15),(R Z7586 u116 116),(R u68 Z162 68)⟩,⟨(R Z968 u87 87),(R Z5093 u86 86),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1937,Z5697,Z1937,Z1937⟩,⟨(R u121 Z2942 121),Z6580,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4344,(R (R (R Z7768 u30 30) u64 64) u116 116),(R u68 Z365 68)⟩,⟨(R u121 Z1274 121),(R Z5223 u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2209,Z5827,Z2209,Z2209⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z6852 u46 46),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4668,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1436 124),Z5357,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2494,(R Z6162 u116 116),Z2494,Z2494⟩,⟨Z3505,(R Z7108 u30 30),Z3505,Z3505⟩⟩,⟨⟨Z733,(R Z4971 u15 15),Z733,Z733⟩,⟨Z1720,Z5488,Z1720,Z1720⟩,⟨(R u117 Z2742 117),(R Z6394 u116 116),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3732,(R Z7421 u116 116),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,Z7456,(R u65 Z22 65)⟩,⟨(R u78 Z786 78),(R (R Z5011 u15 15) u103 103),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1789,(R Z5540 u103 103),Z1789,Z1789⟩,⟨(R u117 Z2784 117),Z6462,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4168 u86 86),(R (R Z7651 u30 30) u64 64),(R u65 Z206 65)⟩,⟨Z1023,(R (R Z5146 u86 86) u103 103),Z1023,Z1023⟩,⟨Z1984,(R Z5733 u103 103),Z1984,Z1984⟩,⟨(R u57 Z3013 57),(R Z6668 u116 116),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4509,(R Z7821 u116 116),(R u65 Z424 65)⟩,⟨Z1328,(R (R Z5261 u87 87) u103 103),Z1328,Z1328⟩,⟨(R u124 Z2276 124),Z5972,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3372,Z6964,Z3372,Z3372⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z4904 u15 15) u86 86) u87 87),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u78 Z1532 78),Z5396,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6242,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3577,(R Z7178 u30 30),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3854,Z7501,(R u4 (R u1 Z38 1) 4)⟩,⟨Z859,(R Z5034 u15 15),Z859,Z859⟩,⟨(R u4 Z1833 4),Z5571,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2899 120),Z6512,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4214 u87 87) u106 106),(R (R Z7695 u30 30) u116 116),(R u78 Z263 78)⟩,⟨Z1132,(R Z5170 u86 86),Z1132,Z1132⟩,⟨(R Z2078 u103 103),(R Z5766 u106 106),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6730 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4554 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1359,(R Z5285 u87 87),Z1359,Z1359⟩,⟨Z2376,(R Z6022 u116 116),Z2376,Z2376⟩,⟨Z3420,(R Z7023 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z651,(R (R (R Z4926 u15 15) u87 87) u103 103),Z651,Z651⟩,⟨Z1591,(R Z5444 u106 106),Z1591,Z1591⟩,⟨Z2635,Z6308,Z2635,Z2635⟩,⟨Z3629,(R Z7274 u46 46),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3886,(R Z7544 u116 116),(R u4 Z147 4)⟩,⟨Z917,(R (R Z5066 u86 86) u87 87),Z917,Z917⟩,⟨(R u53 Z1885 53),Z5672,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2922 57),(R Z6550 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z334,Z4291,(R (R Z7744 u30 30) u46 46),Z334⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z5203 u87 87),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R Z2157 u46 46),Z5801,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3209,Z6799,Z3209,Z3209⟩⟩,⟨⟨Z541,Z4616,Z541,Z541⟩,⟨(R u32 Z1395 32),Z5320,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u47 Z2415 47),Z6114,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3475,Z7071,Z3475,Z3475⟩⟩,⟨⟨(R u78 Z694 78),(R Z4951 u15 15),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5468 u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2724 53),(R Z6346 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3689,(R (R Z7361 u30 30) u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4098 u15 15),(R (R Z7595 u30 30) u116 116),(R u68 Z166 68)⟩,⟨(R u4 Z976 4),(R Z5107 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1949 u46 46),(R (R Z5710 u103 103) u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2946,Z6610,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z372 68),Z4366,(R Z7778 u46 46),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R Z5227 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,Z5842,Z2230,Z2230⟩,⟨Z3317,(R Z6874 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z577 68),Z4672,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1470 u30 30),(R Z5366 u103 103),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2498,Z6178,Z2498,Z2498⟩,⟨Z3530,Z7121,Z3530,Z3530⟩⟩,⟨⟨Z739,(R Z4977 u15 15),Z739,Z739⟩,⟨Z1729,Z5494,Z1729,Z1729⟩,⟨(R u117 Z2747 117),(R Z6409 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3739,(R Z7430 u46 46),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37068 ok37068)
