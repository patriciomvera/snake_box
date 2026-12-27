import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s36895 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391789) (lf 7674584212968361459744) (lf 90117)) (node (lf 88859811120682653817520134) (lf 963883575726948357) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 1080966172667183162) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280644) (lf 1022439173552586808) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1384593) (lf 3490139) (lf 1153035864822644772) (lf 1384593)) (node (lf 130304812884109) (lf 1080989263955099748) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092016033906830) (lf 1008923970718318676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315693645) (lf 1152999579327774732) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 12214902838) (lf 1153040263674527792) (lf 1204243)) (node (lf 12684927125) (lf 13825114190) (lf 12684927125) (lf 12684927125)) (node (lf 122610110881991) (lf 1022421578413490188) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 1153022669206519822) (lf 1728691) (lf 1728691))) (node (node (lf 14698111115) (lf 1135001673158066220) (lf 8191327250706466537534) (lf 14698111115)) (node (lf 16980091053) (lf 8265123224305089069100) (lf 16980091053) (lf 16980091053)) (node (lf 69825364451407) (lf 124804905369626) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249050849) (lf 140747421319188) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1204359) (lf 3506491) (lf 855787294031331360) (lf 1204359)) (node (lf 3825541157) (lf 123154362794068) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 113255335444556) (lf 1663051) (lf 1663051)) (node (lf 130857387704486) (lf 12617318499) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 10403029131) (lf 3457383) (lf 7674701309857208188966) (lf 10403029131)) (node (lf 12819193999) (lf 1144046255808168048) (lf 12819193999) (lf 12819193999)) (node (lf 123709085573321) (lf 8855419057754612645974) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523735143) (lf 846773496364531724) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 14630821978) (lf 7674728341350577111096) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 17046683732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287332425) (lf 1022418280012775438) (lf 53332287332425) (lf 53332287332425)) (node (lf 17181638840) (lf 999920073085534222) (lf 17181638840) (lf 17181638840))) (node (node (lf 12684894349) (lf 1026920777309929477) (lf 999920076709412932) (lf 12684894349)) (node (lf 175926021652512) (lf 927841584031563830) (lf 175926021652512) (lf 175926021652512)) (node (lf 1144037465621446862) (lf 124805308022816) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3293449) (lf 7674638250666331865110) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1220741) (lf 3260743) (lf 7674737335355692335136) (lf 1220741)) (node (lf 10994520700901422022666) (lf 1080981567239487574) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12248998395249496195084) (lf 1080983764853276748) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 893027) (lf 140752723673156) (lf 893027) (lf 893027))) (node (node (lf 774698310208405636) (lf 3539313) (lf 7969822198936891752496) (lf 774698310208405636)) (node (lf 11216124826914660876304) (lf 12214435894) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5704933443) (lf 9298167939321234718810) (lf 5704933443) (lf 5704933443)) (node (lf 13577312605488510992464) (lf 7674728317161321299980) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963870385950048390) (lf 16912523388) (lf 999903583498125374) (lf 963870385950048390)) (node (lf 12416639129) (lf 131956428636256) (lf 12416639129) (lf 12416639129)) (node (lf 12765696389844702937114) (lf 103364025933844) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 208915598835820) (lf 720657311219318804) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1297089471455625232) (lf 981886982274367546) (lf 8191327260602071187536) (lf 1297089471455625232)) (node (lf 55531042054213) (lf 1144014369366638646) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490649) (lf 140754334023716) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277077) (lf 7674737329858134196246) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204817) (lf 3424597) (lf 7969786163542802956324) (lf 204817)) (node (lf 11068532859376786292748) (lf 1144034160575987717) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912858300559) (lf 8265105228598277226574) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958115) (lf 140752723771472) (lf 1958115) (lf 1958115))) (node (node (lf 3288473613) (lf 3506557) (lf 1153025970023153712) (lf 3288473613)) (node (lf 1466531) (lf 123157785346106) (lf 1466531) (lf 1466531)) (node (lf 102762974708232082422267924) (lf 9372026978707803340900) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153054011597390000) (lf 8191029986742780477454) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10805780629) (lf 94567060373548) (lf 140751985410136) (lf 10805780629)) (node (lf 105016045559963) (lf 9371783753541599313964) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224362949183415074970) (lf 1022424877619511318) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 115457101795695841518534718) (lf 120958896734228) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10773348921001831055364) (lf 119855827861580) (lf 140752387375198) (lf 10773348921001831055364)) (node (lf 98531217821735768226848774) (lf 9372026953419035902006) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9445746397716005191840) (lf 138001327194160) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277089) (lf 990879889286758426) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286727) (lf 3522861) (lf 846773497706709024) (lf 286727)) (node (lf 15503532199) (lf 1008919575289135182) (lf 15503532199) (lf 15503532199)) (node (lf 5973286981) (lf 8855401027962940342330) (lf 5973286981) (lf 5973286981)) (node (lf 130307497435301) (lf 124807321976894) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1646761) (lf 3408225) (lf 846773498109362214) (lf 1646761)) (node (lf 8707709976289488486540) (lf 1144039658604183652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192783) (lf 1144031961552699476) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315497005) (lf 7674512144379207122956) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422773267) (lf 622597) (lf 1153043562209460272) (lf 3422773267)) (node (lf 103366039732372) (lf 125358150811726) (lf 103366039732372) (lf 103366039732372)) (node (lf 122609976631447) (lf 1022435872064864268) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564565) (lf 140750105985038) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805797005) (lf 1144008872412823596) (lf 140750239891518) (lf 10805797005)) (node (lf 8523341879) (lf 9371954890327439704108) (lf 8523341879) (lf 8523341879)) (node (lf 140202833862875) (lf 1022413883174158368) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162371) (lf 6789122477532624715798) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3408193) (lf 999902482107449376) (lf 1335435)) (node (lf 7046897705) (lf 126452897726548) (lf 7046897705) (lf 7046897705)) (node (lf 6107553867) (lf 1144027563506122828) (lf 6107553867) (lf 6107553867)) (node (lf 62129454243941) (lf 17181925564) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624270987) (lf 3260777) (lf 8191246172719034187814) (lf 13624270987)) (node (lf 855780697633505422) (lf 11543347244) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132505178595473) (lf 8855446079352376918102) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114734831) (lf 1153018271025725452) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220755) (lf 15033491552) (lf 8191291218610912624696) (lf 1220755)) (node (lf 101717107859607) (lf 126458199326806) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438467608) (lf 1022425976594284558) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007707) (lf 140747018665998) (lf 1007707) (lf 1007707))) (node (node (lf 14832279693) (lf 1080963975053443126) (lf 7969930297422576746566) (lf 14832279693)) (node (lf 4765294659) (lf 1026920777310109750) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 1022418281489170468) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244301) (lf 990893083158052886) (lf 3244301) (lf 3244301)))) (node (node (node (lf 122887) (lf 3391821) (lf 8191291205416773091360) (lf 122887)) (node (lf 11611234443) (lf 1144031962157006934) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531337228) (lf 1080987063388209228) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909387) (lf 1022439174492110918) (lf 909387) (lf 909387))) (node (node (lf 1216014781417381894) (lf 3473779) (lf 1153022671488221232) (lf 1216014781417381894)) (node (lf 16174686377) (lf 119858981978166) (lf 16174686377) (lf 16174686377)) (node (lf 14698602707) (lf 9371972930014716657754) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363537) (lf 1153030365653811212) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825410071) (lf 17046741118) (lf 999906882033008708) (lf 3825410071)) (node (lf 1515689) (lf 131956697071716) (lf 1515689) (lf 1515689)) (node (lf 122610379350219) (lf 1022431474555158548) (lf 122610379350219) (lf 122610379350219)) (node (lf 1153060609606910172) (lf 6789194534027151147028) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 2617548835) (lf 1080966172666970117) (lf 120960238551120) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 8855401025763917086774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345490593) (lf 124807187578918) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211543) (lf 1153030366324899862) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598041) (lf 3424599) (lf 990893084097576996) (lf 598041)) (node (lf 103915728511147) (lf 1026943869403299936) (lf 103915728511147) (lf 103915728511147)) (node (lf 122609573945487) (lf 8412697195586731589710) (lf 122609573945487) (lf 122609573945487)) (node (lf 1859787) (lf 124809066119256) (lf 1859787) (lf 1859787))) (node (node (lf 5436219409) (lf 3408255) (lf 1153029268558086192) (lf 5436219409)) (node (lf 12282388627) (lf 138550948364346) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 15235252347) (lf 52232775721031) (lf 52232775721031)) (node (lf 958515) (lf 846764700405596174) (lf 958515) (lf 958515))) (node (node (lf 14563942553) (lf 981879282806915077) (lf 122058408001630) (lf 14563942553)) (node (lf 9224227824150620029082) (lf 1008900880974053420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 124809334931478) (lf 16980353243) (lf 16980353243)) (node (lf 140203773386943) (lf 7674728321559367811092) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125905692565667) (lf 125353251864652) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486189767) (lf 1008908577555447866) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859683) (lf 1022435874480783408) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 855787293628678170) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3227961) (lf 8191147090228696973344) (lf 548875)) (node (lf 15503646887) (lf 1035941173053407310) (lf 15503646887) (lf 15503646887)) (node (lf 7047159881) (lf 9298140900131284402234) (lf 7047159881) (lf 7047159881)) (node (lf 1062975421309026468) (lf 108864268427334) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1812045835) (lf 3375461) (lf 1153018272770555942) (lf 1812045835)) (node (lf 11879669903) (lf 1080990363466727526) (lf 11879669903) (lf 11879669903)) (node (lf 53331750395921) (lf 1144037459110920276) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980484325) (lf 1153003977374351372) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013707411) (lf 13825515598) (lf 120958897029176) (lf 12013707411)) (node (lf 31339772796967) (lf 139651802185806) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917878962176150) (lf 140752723214348) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7986798679) (lf 8191237152325639897102) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684845205) (lf 100064618446902) (lf 1153030369411907652) (lf 12684845205)) (node (lf 17114325179) (lf 7600896327959819272246) (lf 17114325179) (lf 17114325179)) (node (lf 122610245099727) (lf 1022421579755667488) (lf 122610245099727) (lf 122610245099727)) (node (lf 3416479) (lf 990879889018322966) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 3178821) (lf 7969849211738563002400) (lf 1597603)) (node (lf 11879653541) (lf 139647037456468) (lf 11879653541) (lf 11879653541)) (node (lf 14698537163) (lf 131948912214092) (lf 14698537163) (lf 14698537163)) (node (lf 62129454243881) (lf 124807321288766) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1155085) (lf 3391851) (lf 1153035864956862502) (lf 1155085)) (node (lf 1071961176731336846) (lf 119858310889516) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1008921229322158224) (lf 9371972927815693402198) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16040911055) (lf 936852085981970444) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777027746147745798) (lf 15435874309) (lf 120958627938360) (lf 10256777027746147745798)) (node (lf 855785096552530070) (lf 123159932829786) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14564384969) (lf 1022439170734014478) (lf 14564384969) (lf 14564384969)) (node (lf 2056411) (lf 7969669061156398088212) (lf 2056411) (lf 2056411))) (node (node (lf 990879889287708812) (lf 1144014369836744758) (lf 1153035867104346182) (lf 990879889287708812)) (node (lf 13624729795) (lf 8043708257722201391158) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315872) (lf 1022424878559035428) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162383) (lf 972880883672088598) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1171591) (lf 3408207) (lf 1153040262600785952) (lf 1171591)) (node (lf 12550758563) (lf 1026940570868416602) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784527) (lf 1080989262411497548) (lf 52232238784527) (lf 52232238784527)) (node (lf 1007659) (lf 972891875365814352) (lf 1007659) (lf 1007659))) (node (node (lf 13892706443) (lf 3449251) (lf 972880885416919088) (lf 13892706443)) (node (lf 1080961228892078224) (lf 131953610063926) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698569875) (lf 8855464099248444571744) (lf 14698569875) (lf 14698569875)) (node (lf 141303419347121) (lf 1153040261258608652) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5972893717) (lf 819749699241558060) (lf 140750777450566) (lf 5972893717)) (node (lf 34638576050203) (lf 138553901154406) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733373595) (lf 140752723279892) (lf 121510733373595) (lf 121510733373595)) (node (lf 1139548160517701820) (lf 1153018271562596372) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11476967587) (lf 1135009369739460666) (lf 140751447851088) (lf 11476967587)) (node (lf 125357547602052) (lf 8412697182392592056374) (lf 125357547602052) (lf 125357547602052)) (node (lf 141302345474257) (lf 1022431475763118118) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326231) (lf 8191327228716233981974) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1253511) (lf 3227993) (lf 120958896865316) (lf 1253511)) (node (lf 103915728511141) (lf 1080987063388209159) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609439694991) (lf 9298167932724164952142) (lf 122609439694991) (lf 122609439694991)) (node (lf 1663147) (lf 17181728988) (lf 1663147) (lf 1663147))) (node (node (lf 14026940559) (lf 3539327) (lf 1153030368069730352) (lf 14026940559)) (node (lf 12416606373) (lf 14362001484) (lf 12416606373) (lf 12416606373)) (node (lf 52232641372183) (lf 1022399588180606988) (lf 52232641372183) (lf 52232641372183)) (node (lf 811091) (lf 8191102044336818536462) (lf 811091) (lf 811091))) (node (node (lf 50031738707979) (lf 1008900883591462956) (lf 1153029269497610302) (lf 50031738707979)) (node (lf 12685107373) (lf 8855364991469339918380) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 1022407285701640218) (lf 53332690034775) (lf 53332690034775)) (node (lf 1148555359906676926) (lf 990906277163565076) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15369314469) (lf 131948912148485) (lf 15369314469) (lf 15369314469)) (node (lf 127008023109831) (lf 8043708259921224646714) (lf 127008023109831) (lf 127008023109831)) (node (lf 811043) (lf 140752723509296) (lf 811043) (lf 811043)) (node (lf 3162407) (lf 1153030366593335322) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 7674674284960909033504) (lf 1138821)) (node (lf 3288670247) (lf 1135020364855738446) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 9298167921729048674362) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798886) (lf 124809066807384) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2885804043) (lf 3506533) (lf 855787294433984550) (lf 2885804043)) (node (lf 12819243151) (lf 1144040758250029158) (lf 12819243151) (lf 12819243151)) (node (lf 101553310987325458780586000) (lf 1144046255204073556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1957999) (lf 7674566187574735667212) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 688135) (lf 7674701319752812838968) (lf 14161207443)) (node (lf 30239992635415) (lf 15301640276) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1022405085873045518) (lf 1777753) (lf 1777753)) (node (lf 2097368) (lf 8191291195521168441358) (lf 2097368) (lf 2097368))) (node (node (lf 14832607387) (lf 963870384741597238) (lf 936856481612562500) (lf 14832607387)) (node (lf 4228325409) (lf 8412553067204515938358) (lf 4228325409) (lf 4228325409)) (node (lf 9371954918371161194702) (lf 1022431475360464928) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3178761) (lf 7674584207470803320854) (lf 3178761) (lf 3178761)))) (node (node (node (lf 172037) (lf 3342661) (lf 7674728328156437577760) (lf 172037)) (node (lf 3020251171) (lf 1026938371710943318) (lf 3020251171) (lf 3020251171)) (node (lf 981897982089117834) (lf 1144031961552699468) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13282128667113555558440) (lf 1022435875822960708) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 140752253665318) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 131952938975276) (lf 3288702993) (lf 3288702993)) (node (lf 1080987069898621072) (lf 9372081014206750490710) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1958095) (lf 7231979437793722482700) (lf 1958095) (lf 1958095))) (node (node (lf 819738705199775878) (lf 16107217008) (lf 891817192441036862) (lf 819738705199775878)) (node (lf 1515577) (lf 138553095848026) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 1022405086275698708) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1711436586065756268) (lf 7674566191972782178324) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 990895282853150860) (lf 927843786880041018) (lf 999907975907491910) (lf 990895282853150860)) (node (lf 1613893) (lf 963870381587464246) (lf 1613893) (lf 1613893)) (node (lf 123710025212113) (lf 124809335046180) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326223) (lf 7674701301061115166742) (lf 3326223) (lf 3326223)))) (node (node (node (lf 139271) (lf 3244369) (lf 1153043561135718432) (lf 139271)) (node (lf 24741897609229) (lf 1080983766262743130) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465358) (lf 1144046255204073548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941731) (lf 999913473130086480) (lf 1941731) (lf 1941731))) (node (node (lf 2214731791) (lf 3391869) (lf 140750106263600) (lf 2214731791)) (node (lf 3959840803) (lf 113262180548666) (lf 3959840803) (lf 3959840803)) (node (lf 48933972254741) (lf 9371981940512506298464) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153054011731837104) (lf 1153002877996924942) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10268893333) (lf 94566926090284) (lf 114361826607184) (lf 10268893333)) (node (lf 11585104751532957843482) (lf 139654889193596) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 120410684874907) (lf 1022418280549646358) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902529118) (lf 828743702276407316) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351717) (lf 9060384844) (lf 1153043564893814872) (lf 1351717)) (node (lf 56630687948871) (lf 8486529194683838267446) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709622460577) (lf 140752723427366) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277083) (lf 1153043560464629782) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253509) (lf 3359067) (lf 7674701308757696561188) (lf 1253509)) (node (lf 130304812916909) (lf 1035953267547095140) (lf 130304812916909) (lf 130304812916909)) (node (lf 8191291231262545068174) (lf 9298194954321929224270) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389533805) (lf 17181728872) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879587985) (lf 119855827861509) (lf 936845486496284720) (lf 11879587985)) (node (lf 12013838485) (lf 15435874380) (lf 12013838485) (lf 12013838485)) (node (lf 103367511432038389123694614) (lf 1022408384273760268) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056419) (lf 8191147080333092323342) (lf 2056419) (lf 2056419))) (node (node (lf 1270064576834265098) (lf 1080958476085460997) (lf 990906279982137406) (lf 1270064576834265098)) (node (lf 139100906021037) (lf 1144008871808499756) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701911) (lf 1022424877887946778) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249067249) (lf 8191327227616722354196) (lf 17249067249) (lf 17249067249))) (node (node (lf 56628540153895) (lf 139646433067013) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489772093574) (lf 963872580610719802) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859747) (lf 1022421581366280248) (lf 1859747) (lf 1859747)) (node (lf 3326247) (lf 140752253567002) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548869) (lf 3440941) (lf 7674593220167616217120) (lf 548869)) (node (lf 10847144912192706764806) (lf 963883579015348302) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5973286983) (lf 1144016568389894202) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280612) (lf 124806918635576) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1646737) (lf 3539291) (lf 120957285761060) (lf 1646737)) (node (lf 6936768500368374268044) (lf 1135032459349426276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 1026938369496236116) (lf 1712209) (lf 1712209)) (node (lf 7315693613) (lf 5903624713299868942348) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 12214919222) (lf 999920075367235632) (lf 1543675923)) (node (lf 103366442500260) (lf 117661569302606) (lf 103366442500260) (lf 103366442500260)) (node (lf 122610110881943) (lf 1022424876948422668) (lf 122610110881943) (lf 122610110881943)) (node (lf 137454121795762) (lf 855787292823371790) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 14698373275) (lf 1144008871808172037) (lf 999920076306759742) (lf 14698373275)) (node (lf 1564735) (lf 9371927868729675431980) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 140752723329050) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304224686305) (lf 846761402407534614) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1335431) (lf 3522875) (lf 936852087324147744) (lf 1335431)) (node (lf 7046766629) (lf 125351037140997) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 981897974504865868) (lf 5302231115) (lf 5302231115)) (node (lf 1071983720075411622) (lf 15235252328) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11476770955) (lf 3178857) (lf 855775195645329446) (lf 11476770955)) (node (lf 12819161231) (lf 1144052852877934716) (lf 12819161231) (lf 12819161231)) (node (lf 132505178595529) (lf 9371927891819419615318) (lf 132505178595529) (lf 132505178595529)) (node (lf 7449927759) (lf 7231916387398939181068) (lf 7449927759) (lf 7449927759))) (node (node (lf 1243006692703223812) (lf 14630838362) (lf 7674737348549831868472) (lf 1243006692703223812)) (node (lf 93696104730988573316399126) (lf 119861129461846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287332377) (lf 103363623280654) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056315) (lf 140752253468686) (lf 2056315) (lf 2056315))) (node (node (lf 14832377997) (lf 1026920779524898870) (lf 140752253911108) (lf 14832377997)) (node (lf 175926021586976) (lf 100061195894838) (lf 175926021586976) (lf 175926021586976)) (node (lf 1144036915530088654) (lf 140752723378208) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3326217) (lf 990888685111476246) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1351813) (lf 3293511) (lf 891800694129475616) (lf 1351813)) (node (lf 1417387) (lf 1080981567373705302) (lf 1417387) (lf 1417387)) (node (lf 100344827885064449117683724) (lf 1144034160575987788) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893003) (lf 140754334285892) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 3359091) (lf 990893084902883376) (lf 1171471)) (node (lf 11879686313) (lf 113261912113206) (lf 11879686313) (lf 11879686313)) (node (lf 5704933395) (lf 9371954915616207143002) (lf 5704933395) (lf 5704933395)) (node (lf 13577312605488510992432) (lf 990899679556829196) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1253401) (lf 16912449543) (lf 104466221957182) (lf 1253401)) (node (lf 1515703) (lf 138553498501216) (lf 1515703) (lf 1515703)) (node (lf 12765696388194831515674) (lf 124807187431444) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304224653501) (lf 1153009475469443092) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15100813465) (lf 1026922976333217797) (lf 972891875701358672) (lf 15100813465)) (node (lf 55531042086981) (lf 8043744286519220420662) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179297) (lf 1022413883576811558) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293461) (lf 7969885235038023893014) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335889) (lf 3473749) (lf 990888686051000356) (lf 335889)) (node (lf 11068532857727317475340) (lf 1144034161180262490) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 122609573945543) (lf 8855401038958056620110) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056431) (lf 120960775381080) (lf 2056431) (lf 2056431))) (node (node (lf 5435957261) (lf 3539325) (lf 7674728336952530599984) (lf 5435957261)) (node (lf 1466515) (lf 125356808634426) (lf 1466515) (lf 1466515)) (node (lf 12544308434414017740820) (lf 9372081021903331885156) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974965) (lf 1153003977508569102) (lf 974965) (lf 974965))) (node (node (lf 12416393365) (lf 963864884028997637) (lf 122060556173406) (lf 12416393365)) (node (lf 103916399648923) (lf 927836086473424940) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 1022425977131155478) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358887647) (lf 140750106034196) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10773348923201055662084) (lf 123151745384455) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 98531217821735768159698950) (lf 9372080996614564446262) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9445746397716005126304) (lf 1022424879364341808) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326241) (lf 7010501423015074758682) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548871) (lf 3309873) (lf 7674638256163890004000) (lf 548871)) (node (lf 12282290339) (lf 1026933971449659397) (lf 12282290339) (lf 12282290339)) (node (lf 7047028805) (lf 9371909862027747311674) (lf 7047028805) (lf 7047028805)) (node (lf 129757741859012) (lf 138001461510206) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 7379454317793767374980) (lf 3473761) (lf 7674638259462424887334) (lf 7379454317793767374980)) (node (lf 8707709974640019669132) (lf 1144039658134208519) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434513) (lf 1144034160575987796) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177957) (lf 1153002877862707212) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570256915) (lf 1089612) (lf 140749300367408) (lf 5570256915)) (node (lf 103366442385556) (lf 126457662455886) (lf 103366442385556) (lf 103366442385556)) (node (lf 118211661586583) (lf 124809334849548) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 990896381156114446) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684894363) (lf 837769595174993974) (lf 7674737355146901635140) (lf 12684894363)) (node (lf 69823216705591) (lf 9371972904725949218860) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025162959) (lf 1022418281220735008) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195139) (lf 7305631311597431685142) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3473729) (lf 103364831281184) (lf 1597579)) (node (lf 11342766245) (lf 131948912214021) (lf 11342766245) (lf 11342766245)) (node (lf 5302214667) (lf 119852807913548) (lf 5302214667) (lf 5302214667)) (node (lf 57731273498697) (lf 1022424880303865918) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476885643) (lf 3309929) (lf 1153030367398641702) (lf 11476885643)) (node (lf 1071961176731369638) (lf 113261241024556) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132506252353737) (lf 9371954913417183887446) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 7674674273965792755724) (lf 16175194319) (lf 16175194319))) (node (node (lf 1253525) (lf 15301640197) (lf 1153035866164822072) (lf 1253525)) (node (lf 105015642841239) (lf 131955757547606) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691792317210304249880) (lf 1022431474152505358) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1007675) (lf 5903633724897170210836) (lf 1007675) (lf 1007675))) (node (node (lf 14832607381) (lf 1080963975187660854) (lf 990906280519008326) (lf 14832607381)) (node (lf 13356277955) (lf 1035927976699068470) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 103365099675684) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260685) (lf 855787293360242710) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188423) (lf 3457357) (lf 936836690403262496) (lf 188423)) (node (lf 1400995) (lf 1008926172358901850) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 1135030259721961548) (lf 1695823) (lf 1695823)) (node (lf 909355) (lf 124807858159686) (lf 909355) (lf 909355))) (node (node (lf 1216014781350232070) (lf 3506547) (lf 855787295105073200) (lf 1216014781350232070)) (node (lf 16174686353) (lf 123157516910646) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 9372026973210245202010) (lf 14430134467) (lf 14430134467)) (node (lf 141303419363505) (lf 990906276626694156) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5972893719) (lf 17046683655) (lf 140750643232836) (lf 5972893719)) (node (lf 1515673) (lf 138553766936676) (lf 1515673) (lf 1515673)) (node (lf 122610379350171) (lf 1022435872601735188) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153060609606910140) (lf 846773496901402644) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 2886000675) (lf 1080966174076698682) (lf 140752254009424) (lf 2886000675)) (node (lf 109964384813188) (lf 9298122883533751631926) (lf 109964384813188) (lf 109964384813188)) (node (lf 123709890961617) (lf 1022421580158320678) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227927) (lf 990906277297782806) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598057) (lf 3473751) (lf 855787294299766820) (lf 598057)) (node (lf 97318390292621) (lf 1035951066443415559) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 8855419053356566134862) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859755) (lf 140752723837016) (lf 1859755) (lf 1859755))) (node (node (lf 9731956877) (lf 3441023) (lf 7674737344151785357360) (lf 9731956877)) (node (lf 12550824099) (lf 139650460008506) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 15234719848) (lf 52232775720983) (lf 52232775720983)) (node (lf 974947) (lf 7674566188674247294990) (lf 974947) (lf 974947))) (node (node (lf 14564139161) (lf 981879285692973100) (lf 140752388063326) (lf 14564139161)) (node (lf 9224227824150619963546) (lf 1035922479140929580) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980386013) (lf 1022439171270885398) (lf 16980386013) (lf 16980386013)) (node (lf 1153061709118554334) (lf 990899680093700116) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 15369281699) (lf 125351037075463) (lf 15369281699) (lf 15369281699)) (node (lf 118211393151171) (lf 1026922976333365306) (lf 118211393151171) (lf 118211393151171)) (node (lf 827491) (lf 124809335144496) (lf 827491) (lf 827491)) (node (lf 3260709) (lf 936852086921494554) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286739) (lf 3277113) (lf 792721502327144480) (lf 286739)) (node (lf 8486322021408760414342) (lf 1080977169192976462) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490512069) (lf 9371927876426256826426) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 114361826566224) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3391845) (lf 7674674288259443916838) (lf 2885787659)) (node (lf 12819243175) (lf 1135033558861054054) (lf 12819243175) (lf 12819243175)) (node (lf 62127843418129) (lf 1144039658134208596) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906676909) (lf 1153006176397639692) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 13825531982) (lf 999902483718062136) (lf 14161191059)) (node (lf 34638441930791) (lf 14362001492) (lf 34638441930791) (lf 34638441930791)) (node (lf 972895731106496662) (lf 140754333827084) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798647) (lf 990900779202691086) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832328853) (lf 927841587722567734) (lf 7969930296323065118788) (lf 14832328853)) (node (lf 17114325175) (lf 7896044233139708969014) (lf 17114325175) (lf 17114325175)) (node (lf 140202699612375) (lf 1130507970812559392) (lf 140202699612375) (lf 140202699612375)) (node (lf 3514795) (lf 720658410730946582) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 990896382364074016) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 981902372551442437) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 139646433132620) (lf 13893197963) (lf 13893197963)) (node (lf 62129454227529) (lf 140754334236734) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42334217707533) (lf 3457387) (lf 8191327237512327004198) (lf 42334217707533)) (node (lf 1071961176328683662) (lf 123156845821996) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1080978823360086160) (lf 8855473100950141190230) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1958119) (lf 972880883000999948) (lf 1958119) (lf 1958119))) (node (node (lf 84023517546404981246148614) (lf 15435874311) (lf 140752253812792) (lf 84023517546404981246148614)) (node (lf 828762948696850582) (lf 125358956118106) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14564384921) (lf 124804100063246) (lf 14564384921) (lf 14564384921)) (node (lf 2056379) (lf 1153006176934510612) (lf 2056379) (lf 2056379))) (node (node (lf 990895282853200020) (lf 1144014369970962486) (lf 8191327255104513048646) (lf 990895282853200020)) (node (lf 14161600707) (lf 8265069186607118663734) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457250336) (lf 1022425978070679588) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211535) (lf 120958896750614) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3457359) (lf 999920074293493792) (lf 1237127)) (node (lf 12550758539) (lf 1035947769988956250) (lf 12550758539) (lf 12550758539)) (node (lf 43435743043599) (lf 1135032458745249868) (lf 43435743043599) (lf 43435743043599)) (node (lf 614443) (lf 1022435876628267088) (lf 614443) (lf 614443))) (node (node (lf 927820697673220230) (lf 3187075) (lf 120958896963632) (lf 927820697673220230)) (node (lf 1466419) (lf 138550679928886) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 9298185957018279116896) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507057660081) (lf 999920072951316492) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825475609) (lf 837764097616855084) (lf 972891881338503248) (lf 3825475609)) (node (lf 32439015923739) (lf 139653412798566) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066955) (lf 1022405086409916438) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 846777894947979284) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 113258757996620) (lf 999920078051590232) (lf 11476983971)) (node (lf 125357748953220) (lf 9371927874227233570870) (lf 125357748953220) (lf 125357748953220)) (node (lf 123709890896033) (lf 1022435873809694758) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162395) (lf 972859989864153110) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1384583) (lf 3277145) (lf 999902482375884836) (lf 1384583)) (node (lf 97318390243469) (lf 1080987064931844192) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439662223) (lf 9371954909019137376334) (lf 122609439662223) (lf 122609439662223)) (node (lf 9224444023323630321834) (lf 17181925596) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715085) (lf 1105925) (lf 7969930285327948841008) (lf 10805715085)) (node (lf 12416606357) (lf 14630469708) (lf 12416606357) (lf 12416606357)) (node (lf 103367511432038939215151174) (lf 1022401787203895308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 811059) (lf 1153012773601722382) (lf 811059) (lf 811059))) (node (node (lf 1270046982567772170) (lf 1026915279751708677) (lf 990900782423916606) (lf 1270046982567772170)) (node (lf 1548475) (lf 9371873825534146887724) (lf 1548475) (lf 1548475)) (node (lf 53332690034767) (lf 1022413882771505178) (lf 53332690034767) (lf 53332690034767)) (node (lf 17249067261) (lf 8191291198819703324692) (lf 17249067261) (lf 17249067261))) (node (node (lf 15369347237) (lf 131950455947340) (lf 15369347237) (lf 15369347237)) (node (lf 7896134315035445444742) (lf 8265069188806141919290) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876195) (lf 140754334122032) (lf 1876195) (lf 1876195)) (node (lf 3211559) (lf 990906277566218266) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 7969822190140798730272) (lf 1204357)) (node (lf 3825541159) (lf 1144027564110495822) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 9371954898024021098554) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563297027211302) (lf 14765490275) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2885902347) (lf 3539301) (lf 999902482510102566) (lf 2885902347)) (node (lf 16040583345) (lf 1135039055815114757) (lf 16040583345) (lf 16040583345)) (node (lf 101553901283135817486237712) (lf 1144052852273938516) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584211047) (lf 990879888347234316) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 1106004) (lf 7969849224932702535736) (lf 12013756563)) (node (lf 34638307581975) (lf 15435874388) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 1022407284896333838) (lf 53332287348821) (lf 53332287348821)) (node (lf 2097336) (lf 1153035863346249742) (lf 2097336) (lf 2097336))) (node (node (lf 10805747853) (lf 981884783251111990) (lf 1153035866970128452) (lf 10805747853)) (node (lf 4228259873) (lf 8855274924974350483510) (lf 4228259873) (lf 4228259873)) (node (lf 1008928926708973774) (lf 1022435873407041568) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211529) (lf 7674593214670058078230) (lf 3211529) (lf 3211529)))) (node (node (node (lf 303109) (lf 3162439) (lf 990899680899006496) (lf 303109)) (node (lf 3959791659) (lf 1026938371845161046) (lf 3959791659) (lf 3959791659)) (node (lf 44535388921869) (lf 1008926169741606988) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282160193960348811304) (lf 124809335308356) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9887797121270329483268) (lf 3441009) (lf 1153043561538371622) (lf 9887797121270329483268)) (node (lf 7583703085) (lf 138550008840236) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 8412724223781565628506) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 990896381021896716) (lf 1974385) (lf 1974385))) (node (node (lf 963853893275631750) (lf 16107044871) (lf 936853188714823742) (lf 963853893275631750)) (node (lf 3825655849) (lf 139652607492186) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 1022407285298987028) (lf 1794139) (lf 1794139)) (node (lf 208915598884980) (lf 7969714097152671875092) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1318945) (lf 963872580610506757) (lf 1153043563685855302) (lf 1318945)) (node (lf 46734412128323) (lf 981884780365381686) (lf 46734412128323) (lf 46734412128323)) (node (lf 141302345490653) (lf 1022439172210409508) (lf 141302345490653) (lf 141302345490653)) (node (lf 3178773) (lf 990896381692985366) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204807) (lf 3260753) (lf 140748226625568) (lf 204807)) (node (lf 26941055082509) (lf 1080983766396960858) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644899552838074382) (lf 1144052852273938508) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056429) (lf 1022439175163199568) (lf 2056429) (lf 2056429))) (node (node (lf 3288473615) (lf 3416479) (lf 7674701315354766327856) (lf 3288473615)) (node (lf 3959840787) (lf 12482936890) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486623812) (lf 9372026976508780085344) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1085498367919390896) (lf 5903633721598635327502) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805780631) (lf 927836090164428844) (lf 140751448539216) (lf 10805780631)) (node (lf 11585104749883086422042) (lf 819749695282135084) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956933029675210) (lf 103364160151574) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902529086) (lf 855787293226024980) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528357437477) (lf 117653516156933) (lf 122060555485278) (lf 55528357437477)) (node (lf 98530627489893313900199942) (lf 9371972910223507357750) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345441441) (lf 140754334040102) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178785) (lf 140747555536918) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384581) (lf 3391835) (lf 855774096133701668) (lf 1384581)) (node (lf 130304007577741) (lf 1035953267681312868) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781587041621250719886) (lf 9371981930616901648462) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584194637) (lf 17181925480) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027071633) (lf 131950455947269) (lf 1153035865627951152) (lf 14027071633)) (node (lf 12685090981) (lf 16107044940) (lf 12685090981) (lf 12685090981)) (node (lf 122610110882003) (lf 1022413881831981068) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 1153018271159943182) (lf 2056403) (lf 2056403))) (node (node (lf 12550627475) (lf 1080958477495304236) (lf 8191291221909447508030) (lf 12550627475)) (node (lf 16980091067) (lf 8043744281021662281772) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701903) (lf 1022431474957811738) (lf 69825498701903) (lf 69825498701903)) (node (lf 17249067233) (lf 972858890352525332) (lf 17249067233) (lf 17249067233))) (node (node (lf 56628540137507) (lf 139646433067015) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486466157489704943750) (lf 981886979388637242) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 1022424879901212728) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 140747823972378) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90119) (lf 3457325) (lf 747685506053357600) (lf 90119)) (node (lf 10847144912192639614982) (lf 981897977390645326) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047028807) (lf 8043744288718243676218) (lf 7047028807) (lf 7047028807)) (node (lf 107598382910851810972958756) (lf 140752723574840) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1384601) (lf 3318163) (lf 140752253648932) (lf 1384601)) (node (lf 8707709976289488486564) (lf 1135032459483644004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 1035945568885194836) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389501005) (lf 6051198665889813790732) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812111379) (lf 12483338298) (lf 120958091067440) (lf 1812111379)) (node (lf 103366442500244) (lf 119860592590926) (lf 103366442500244) (lf 103366442500244)) (node (lf 119311441649815) (lf 1022425976460066828) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 936852086116188174) (lf 8389566565) (lf 8389566565))) (node (node (lf 981886983751221386) (lf 1144008872278605868) (lf 140752253861950) (lf 981886983751221386)) (node (lf 4228341815) (lf 8486511174787770613804) (lf 4228341815) (lf 4228341815)) (node (lf 123710025195735) (lf 1022407286104293408) (lf 123710025195735) (lf 123710025195735)) (node (lf 17248952545) (lf 7674539171474529533974) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597575) (lf 3350935) (lf 972880884343177248) (lf 1597575)) (node (lf 3825606697) (lf 125351037140999) (lf 3825606697) (lf 3825606697)) (node (lf 6107537483) (lf 1008919572671742028) (lf 6107537483) (lf 6107537483)) (node (lf 127008761233574) (lf 17181409379) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 13624254603) (lf 3211625) (lf 1153025969352065062) (lf 13624254603)) (node (lf 16040583335) (lf 100067101294636) (lf 16040583335) (lf 16040583335)) (node (lf 132506252353743) (lf 8412724221582542372950) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523735119) (lf 7674638245168773726220) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182981044251920580612) (lf 15033475168) (lf 8191246182614638837816) (lf 10182981044251920580612)) (node (lf 101717107957911) (lf 123159664394326) (lf 101717107957911) (lf 101717107957911)) (node (lf 103971162662587912732344344) (lf 124807187382286) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1024123) (lf 999877189581914126) (lf 1024123) (lf 1024123))) (node (node (lf 14832607393) (lf 1035927978779656246) (lf 999906876395864132) (lf 14832607393)) (node (lf 1441185969377509408) (lf 981884780365316150) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1843297) (lf 1022408385884373028) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 1153018271696814102) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1613957) (lf 3342663) (lf 1153030366995988512) (lf 1613957)) (node (lf 11611234467) (lf 1135024762768031830) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531386380) (lf 1026943867054456908) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 892971) (lf 1022435875957178438) (lf 892971) (lf 892971))) (node (node (lf 1215980696489771014) (lf 3391859) (lf 8191183127821809025072) (lf 1215980696489771014)) (node (lf 11879686289) (lf 12214501430) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 8486529214475047567450) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510795824) (lf 882782499758440460) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910037) (lf 16912539772) (lf 140750240579646) (lf 1677910037)) (node (lf 12416639145) (lf 139653010145376) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825607806998102042) (lf 1022421578950361108) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224522429) (lf 6493992585651732906004) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15100813457) (lf 1026922978548154426) (lf 1153040265822011472) (lf 15100813457)) (node (lf 97926090784102505085681668) (lf 8412679167994082541622) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345490641) (lf 1022418281623388198) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326229) (lf 990900779739562006) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598033) (lf 3490133) (lf 1153018272636338212) (lf 598033)) (node (lf 11068532859376786243596) (lf 1026943869269082208) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 131405666967751) (lf 9371909873022863589454) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958091) (lf 124809335472216) (lf 1958091) (lf 1958091))) (node (node (lf 3288604689) (lf 3359103) (lf 990899681972748336) (lf 3288604689)) (node (lf 12550856883) (lf 126456320278586) (lf 12550856883) (lf 12550856883)) (node (lf 12544308436063486509076) (lf 9372081023002843512934) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 958563) (lf 1153006176531857422) (lf 958563) (lf 958563))) (node (node (lf 14563877013) (lf 963864887183458348) (lf 14765490280) (lf 14563877013)) (node (lf 105015911211163) (lf 94563637755948) (lf 105015911211163) (lf 105015911211163)) (node (lf 139103322218715) (lf 1022431474689376278) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304358887615) (lf 990896381558767636) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11342749859) (lf 123154362794060) (lf 11342749859) (lf 11342749859)) (node (lf 118210990497987) (lf 927843783054819386) (lf 118210990497987) (lf 118210990497987)) (node (lf 9445746397715736690848) (lf 1022425978875985968) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3178789) (lf 990888685379911706) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 7969786161343779700768) (lf 155659)) (node (lf 15503515811) (lf 1026933973664432206) (lf 15503515811) (lf 15503515811)) (node (lf 5973352521) (lf 8265123232001670463546) (lf 5973352521) (lf 5973352521)) (node (lf 129757741858980) (lf 107764756799556) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 1138699) (lf 3490145) (lf 7969786164642314584102) (lf 1138699)) (node (lf 8707709976289488437388) (lf 1144039658738401380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843418185) (lf 1026943867054456916) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980517101) (lf 846759202713157644) (lf 16980517101) (lf 16980517101))) (node (node (lf 10134659219) (lf 622599) (lf 855787295641944120) (lf 10134659219)) (node (lf 1499191) (lf 131955220676686) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1022439170599796748) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 7305793436785970806798) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832378011) (lf 837769595309211702) (lf 8191246189211708604484) (lf 14832378011)) (node (lf 12819325111) (lf 9371981911925203976236) (lf 12819325111) (lf 12819325111)) (node (lf 140202833862871) (lf 103364831240224) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227907) (lf 7674566193072293806102) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3522881) (lf 140750106132512) (lf 1335443)) (node (lf 11879653543) (lf 131950455947348) (lf 11879653543) (lf 11879653543)) (node (lf 6107521035) (lf 123151745450060) (lf 6107521035) (lf 6107521035)) (node (lf 57731273498665) (lf 1022425979815510078) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624369291) (lf 3342697) (lf 990906278371524646) (lf 13624369291)) (node (lf 1071953479747289230) (lf 11543412780) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132506252353681) (lf 8486529212276024311894) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974511) (lf 990893082486964236) (lf 1974511) (lf 1974511))) (node (node (lf 1237015) (lf 15301910628) (lf 990910677626060856) (lf 1237015)) (node (lf 105015642742935) (lf 138552827412566) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509769) (lf 1022435872199081998) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072827) (lf 6789077440436839301140) (lf 2072827) (lf 2072827))) (node (node (lf 14832607373) (lf 1135007170581987382) (lf 8191291226307494019142) (lf 14832607373)) (node (lf 13624713411) (lf 1080963973643862070) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 124807187562532) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293453) (lf 891816090379272214) (lf 3293453) (lf 3293453)))) (node (node (node (lf 319495) (lf 3490125) (lf 1153035864554209312) (lf 319495)) (node (lf 1532075) (lf 1026940568519524357) (lf 1532075) (lf 1532075)) (node (lf 52232238784583) (lf 1144037459110920268) (lf 52232238784583) (lf 52232238784583)) (node (lf 811083) (lf 140752723689542) (lf 811083) (lf 811083))) (node (node (lf 9731956875) (lf 3539315) (lf 882808892869345328) (lf 9731956875)) (node (lf 132503030833321) (lf 125356540198966) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134419) (lf 9372081016405773746266) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 8191291194421656813580) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214797333) (lf 17046757502) (lf 972886383780364358) (lf 2214797333)) (node (lf 1531963) (lf 139653278580836) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 124809334915092) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 7674638249566820237332) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3422904355) (lf 1080966174210916410) (lf 999913473465630800) (lf 3422904355)) (node (lf 1026930679425286276) (lf 9371909859828724056118) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345474265) (lf 1022424878693253158) (lf 141302345474265) (lf 141302345474265)) (node (lf 3277079) (lf 8191291199919214952470) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760605869320014184452) (lf 3178841) (lf 936852087592583204) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 1035951068658057312) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609439695047) (lf 9371927887421373104206) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056395) (lf 124809469722718) (lf 2056395) (lf 2056395))) (node (node (lf 10805715087) (lf 3473791) (lf 8191246178216592326704) (lf 10805715087)) (node (lf 12550824083) (lf 13825065036) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 1022395190134030348) (lf 48934106488855) (lf 48934106488855)) (node (lf 974931) (lf 990879888481452046) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 981879285827190828) (lf 17181409384) (lf 1269787)) (node (lf 9224218816401005428890) (lf 1080958476085723180) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138553499295962) (lf 124804636934166) (lf 138553499295962) (lf 138553499295962)) (node (lf 1153061709118554302) (lf 8191237155624174780436) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 11611218085) (lf 125353386082380) (lf 11611218085) (lf 11611218085)) (node (lf 127007486173379) (lf 1080966172667117626) (lf 127007486173379) (lf 127007486173379)) (node (lf 843875) (lf 1022439173015715888) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 140750106083354) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548883) (lf 3309881) (lf 1153018272367902752) (lf 548883)) (node (lf 1384489) (lf 1080977169327194190) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 8412724206189379584058) (lf 14027399367) (lf 14027399367)) (node (lf 57731273252903) (lf 124808529936464) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5033271307) (lf 3424613) (lf 828753597881057318) (lf 5033271307)) (node (lf 11879637135) (lf 1135033558995271782) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192777) (lf 1080990361923141716) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980484269) (lf 6493974566855176880140) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403111059) (lf 688133) (lf 103366441893944) (lf 10403111059)) (node (lf 34638441930775) (lf 14630469716) (lf 34638441930775) (lf 34638441930775)) (node (lf 999917878962077846) (lf 1022398488803180558) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 7986667575) (lf 1153030365788028942) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684845197) (lf 927841587856785462) (lf 990906280384790596) (lf 12684845197)) (node (lf 139650796044470) (lf 8043618185729653817398) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202699612367) (lf 1022424878290599968) (lf 140202699612367) (lf 140202699612367)) (node (lf 3547567) (lf 1153009475603660822) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3227973) (lf 8191210140623480274976) (lf 1089541)) (node (lf 12416589993) (lf 981902375571374166) (lf 12416589993) (lf 12416589993)) (node (lf 14698504387) (lf 1008923970718318668) (lf 14698504387) (lf 14698504387)) (node (lf 62129454227497) (lf 1022425980218163268) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 972868785957175334) (lf 9887652990688889487364)) (node (lf 1450033) (lf 125355869110316) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670224) (lf 9298194958719975735382) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17114718415) (lf 999902480765272076) (lf 17114718415) (lf 17114718415))) (node (node (lf 118207768879251) (lf 15436144742) (lf 999900279326097464) (lf 118207768879251)) (node (lf 855785096552431766) (lf 126458467762266) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15101272265) (lf 140752723230734) (lf 15101272265) (lf 15101272265)) (node (lf 2072701) (lf 6493974571253223391252) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853200012) (lf 102263507484730) (lf 999920076843630662) (lf 990895282853200012)) (node (lf 14161633475) (lf 9298086854736732602422) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401054597152) (lf 1022431475628900388) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244303) (lf 999902481436360726) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3178833) (lf 120957017325600) (lf 1368199)) (node (lf 1417261) (lf 1035947770123173978) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 1144039658134208588) (lf 52232104501263) (lf 52232104501263)) (node (lf 109412288176133264657432618) (lf 972891876976427088) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1187857) (lf 3219847) (lf 999902483181191216) (lf 1187857)) (node (lf 3959873587) (lf 139650191573046) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369477) (lf 9371972933313251541088) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303419117745) (lf 140752253452300) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5972959257) (lf 837764097751072812) (lf 120960239239248) (lf 5972959257)) (node (lf 11585104751532957909034) (lf 138554572243056) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245066907) (lf 1022408384944848918) (lf 122610245066907) (lf 122610245066907)) (node (lf 69826975096895) (lf 7674674278363839266836) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12013854883) (lf 5637767173) (lf 140752254074968) (lf 12013854883)) (node (lf 1630279) (lf 8412724203990356328502) (lf 1630279) (lf 1630279)) (node (lf 141302345474209) (lf 1022439172344627238) (lf 141302345474209) (lf 141302345474209)) (node (lf 3195163) (lf 1153040261929697302) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1646727) (lf 3293529) (lf 140750106165284) (lf 1646727)) (node (lf 130304007577765) (lf 1135030260460388448) (lf 130304007577765) (lf 130304007577765)) (node (lf 131406606491791) (lf 8486529207877977800782) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941613) (lf 124809468772446) (lf 1941613) (lf 1941613))) (node (node (lf 11879456909) (lf 100064618266629) (lf 990906279042613296) (lf 11879456909)) (node (lf 12685041829) (lf 15033172044) (lf 12685041829) (lf 12685041829)) (node (lf 103367511432038939215151126) (lf 1022405085738827788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 679987) (lf 7674638246268285353998) (lf 679987) (lf 679987))) (node (node (lf 1270064574753816586) (lf 1026915281966759980) (lf 1153030369009254462) (lf 1270064574753816586)) (node (lf 16980091067) (lf 963864884029325356) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701915) (lf 103364428587034) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304359002353) (lf 936830093333495828) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8412490009117514285188) (lf 138547391594572) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 8855364999165921312826) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892579) (lf 103366441852984) (lf 1892579) (lf 1892579)) (node (lf 3227943) (lf 1153035864151556122) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 990893083829141536) (lf 1597573)) (node (lf 7046766631) (lf 117656804573268) (lf 7046766631) (lf 7046766631)) (node (lf 14564335817) (lf 8855464078357723643962) (lf 14564335817) (lf 14564335817)) (node (lf 131407143297191) (lf 15235514556) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5033385995) (lf 3359079) (lf 140750106181670) (lf 5033385995)) (node (lf 16040468623) (lf 1135039056419192944) (lf 16040468623) (lf 16040468623)) (node (lf 101553901350691461298454544) (lf 8265123247394833252438) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523751535) (lf 1153009474932572172) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161240211) (lf 14362386518) (lf 990896383974686776) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 16107044948) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 1022408384407977998) (lf 53332287348809) (lf 53332287348809)) (node (lf 17181638840) (lf 8191327224318187470862) (lf 17181638840) (lf 17181638840))) (node (node (lf 12684894357) (lf 981884783385329718) (lf 8191327254005001420868) (lf 12684894357)) (node (lf 3825606689) (lf 9297996782744185028662) (lf 3825606689) (lf 3825606689)) (node (lf 1144037465621479638) (lf 124809335013408) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227913) (lf 846773497035620374) (lf 3227913) (lf 3227913)))) (node (node (node (lf 565253) (lf 3211591) (lf 882793494874718240) (lf 565253)) (node (lf 3959775267) (lf 1035945570965700694) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 1026940568519524428) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960214593576) (lf 1022439174357893188) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11610988683) (lf 3457393) (lf 846777896827027504) (lf 11610988683)) (node (lf 7583703081) (lf 139649520484396) (lf 7583703081) (lf 7583703081)) (node (lf 5839167571) (lf 8486511200076538052698) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 855760901994168332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026202252887867526) (lf 16107233392) (lf 972881985733853246) (lf 7896026202252887867526)) (node (lf 3825655833) (lf 125359358771296) (lf 3825655833) (lf 3825655833)) (node (lf 12765696389844703002698) (lf 1022408384810631188) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 208915598884972) (lf 990879888884105236) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 6509830169) (lf 963872583764852794) (lf 140750776762438) (lf 6509830169)) (node (lf 55531042021443) (lf 1026920777310175286) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212065) (lf 124805576458276) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195157) (lf 1153025968278323222) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335879) (lf 3342673) (lf 846773497975144484) (lf 335879)) (node (lf 11068262641749675245580) (lf 1135026961791287386) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912858300615) (lf 1144027563506171982) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941707) (lf 124808529248336) (lf 1941707) (lf 1941707))) (node (node (lf 5435957263) (lf 3441021) (lf 7969849220534656024624) (lf 5435957263)) (node (lf 1499315) (lf 117660227125306) (lf 1499315) (lf 1499315)) (node (lf 12544182333624451366932) (lf 9372081019704308629600) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9445818464107209818288) (lf 6493929531958414721038) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12416393367) (lf 927836090298646572) (lf 120960776110168) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 8264961094718503436332) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029675162) (lf 124807187447830) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544902398014) (lf 936852086518841364) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10773096719422698307588) (lf 119852807847941) (lf 140752388325470) (lf 10773096719422698307588)) (node (lf 98531217785703672605851654) (lf 9298194941127789690934) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345375905) (lf 103365904982064) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211553) (lf 6493974574551758274586) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646725) (lf 3440987) (lf 1153029267752779812) (lf 1646725)) (node (lf 103915460010125) (lf 1080989262411497477) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297806) (lf 9372026966613175435342) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194605) (lf 5903597691702104670220) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027202705) (lf 11543814188) (lf 8191327243009885143088) (lf 14027202705)) (node (lf 12685090965) (lf 16912449612) (lf 12685090965) (lf 12685090965)) (node (lf 119311441748167) (lf 103363489062924) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 7674674275065304383502) (lf 1859795) (lf 1859795))) (node (node (lf 14698111123) (lf 1080958476085460999) (lf 1153035866567475262) (lf 14698111123)) (node (lf 1548461) (lf 8265105209906579554348) (lf 1548461) (lf 1548461)) (node (lf 52232909938767) (lf 1022435873004388378) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304358904033) (lf 1153040261795479572) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10846928731713944436742) (lf 139647037456460) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1646665) (lf 1008908577555513402) (lf 1646665) (lf 1646665)) (node (lf 57731139018789) (lf 1022425979412856888) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309867) (lf 6493992592248802672672) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155655) (lf 3506477) (lf 6789194540624220913696) (lf 155655)) (node (lf 12282306727) (lf 981897977524863054) (lf 12282306727) (lf 12282306727)) (node (lf 5436416069) (lf 8265105217603160948794) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076771388835266596) (lf 104466221916222) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1646745) (lf 3375457) (lf 6789194543922755797030) (lf 1646745)) (node (lf 8707655931444491223180) (lf 1144039658134208517) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 1080981565829988436) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389500973) (lf 7231790286609372577804) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812127763) (lf 12483354682) (lf 140752253747248) (lf 1812127763)) (node (lf 101167016476820) (lf 123159127523406) (lf 101167016476820) (lf 101167016476820)) (node (lf 122609976631495) (lf 1022431474018287628) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566549) (lf 972880883135217678) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805797013) (lf 1144008871808172039) (lf 1153043563148984382) (lf 10805797013)) (node (lf 8523341883) (lf 8855446056262632734764) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195727) (lf 1022408385615937568) (lf 123710025195727) (lf 123710025195727)) (node (lf 1157564759124345056) (lf 6493974572352735019030) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1204363) (lf 3375425) (lf 120958896832544) (lf 1204363)) (node (lf 7046832169) (lf 125353386082388) (lf 7046832169) (lf 7046832169)) (node (lf 5302214723) (lf 1026933971449659468) (lf 5302214723) (lf 5302214723)) (node (lf 1071983720075411622) (lf 17181728956) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403045515) (lf 3228009) (lf 8191237165519779430438) (lf 10403045515)) (node (lf 16040386703) (lf 102266124582956) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573265) (lf 8486511197877514797142) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194343) (lf 990888684440387596) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243039678253408260) (lf 15033171975) (lf 990906279579484216) (lf 1243039678253408260)) (node (lf 105015777091735) (lf 125358687682646) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691760790363645214744) (lf 1022424877082640398) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1040507) (lf 1153043559927758862) (lf 1040507) (lf 1040507))) (node (node (lf 12684796045) (lf 1035927978913873974) (lf 140750642544708) (lf 12684796045)) (node (lf 1597507) (lf 1008906378532192310) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 1022413883442593828) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195149) (lf 7674674279463350894614) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3375437) (lf 990906277968871456) (lf 1105927)) (node (lf 12550774955) (lf 1135024762902249558) (lf 12550774955) (lf 12550774955)) (node (lf 12249124496039062568972) (lf 1035951066443415628) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909411) (lf 124809335324742) (lf 909411) (lf 909411))) (node (node (lf 9961593089371192508422) (lf 3424627) (lf 828759095439196208) (lf 9961593089371192508422)) (node (lf 16174686381) (lf 117659958689846) (lf 16174686381) (lf 16174686381)) (node (lf 6107586627) (lf 8855464095949909688410) (lf 6107586627) (lf 6107586627)) (node (lf 13577312604388730732592) (lf 1153029266142167052) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214797335) (lf 17046683653) (lf 120959433932868) (lf 2214797335)) (node (lf 12416639129) (lf 126459138850916) (lf 12416639129) (lf 12416639129)) (node (lf 122610379350227) (lf 1022424877485293588) (lf 122610379350227) (lf 122610379350227)) (node (lf 139104127525053) (lf 846766899831537684) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 123156108083344) (lf 1035930177937129530) (lf 999920077514719312) (lf 123156108083344)) (node (lf 97926681079912863791333380) (lf 8486466144289054965814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025113761) (lf 103365233893414) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162391) (lf 8191246163922941165590) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335897) (lf 3408215) (lf 7010591500505180471332) (lf 335897)) (node (lf 97318390292645) (lf 1026943867054456839) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858267791) (lf 8265123242996786741326) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958059) (lf 1022439175700070488) (lf 1958059) (lf 1958059))) (node (node (lf 5436088337) (lf 3383707) (lf 882802290967740464) (lf 5436088337)) (node (lf 12282388643) (lf 131953878499386) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 16845865059) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 6493974567954688507918) (lf 958547) (lf 958547))) (node (node (lf 12416458905) (lf 963864887317676076) (lf 17181671612) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 981879282807177260) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305051) (lf 1022435872735952918) (lf 15101305051) (lf 15101305051)) (node (lf 141304358756543) (lf 1153025968144105492) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11611185315) (lf 125351037075461) (lf 11611185315) (lf 11611185315)) (node (lf 127007083520195) (lf 981886979388571706) (lf 127007083520195) (lf 127007083520195)) (node (lf 9445746396616225063072) (lf 1022431476434206768) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3195173) (lf 1153018271965249562) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3178809) (lf 990888685782564896) (lf 286731)) (node (lf 127005875298467) (lf 1026933973798649934) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047094345) (lf 8412697184591615311930) (lf 7047094345) (lf 7047094345)) (node (lf 125909249589412) (lf 124807724630084) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1006739467) (lf 3514795) (lf 792724800862027814) (lf 1006739467)) (node (lf 12819243179) (lf 1080990363332509798) (lf 12819243179) (lf 12819243179)) (node (lf 62128917192781) (lf 1080987063388209236) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177901) (lf 7674521151578461880332) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 1105996) (lf 936852088934760504) (lf 10403094675)) (node (lf 34638441930803) (lf 138552290541646) (lf 34638441930803) (lf 34638441930803)) (node (lf 999917878962176198) (lf 124803965845516) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8523800631) (lf 7674728318260832927758) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094669) (lf 100064484229174) (lf 891820485338775620) (lf 10403094669)) (node (lf 140200551866551) (lf 837769591349788726) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202833862863) (lf 124807187529760) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260675) (lf 7969714098252183502870) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3547567) (lf 7674701306558673305632) (lf 1597587)) (node (lf 12416524455) (lf 138547525812308) (lf 12416524455) (lf 12416524455)) (node (lf 13893198019) (lf 125351037141068) (lf 13893198019) (lf 13893198019)) (node (lf 62129454243913) (lf 1022435875420307518) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7453250302387237781643) (lf 3359083) (lf 8191291208715307974694) (lf 7453250302387237781643)) (node (lf 1071961176731369614) (lf 117659287601196) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1080987069898670280) (lf 8855464093750886432854) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114718439) (lf 855787292689154060) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256632912558071889926) (lf 15301927012) (lf 999920075904106552) (lf 10256632912558071889926)) (node (lf 855785096552530086) (lf 139652339056726) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101272279) (lf 124809334865934) (lf 15101272279) (lf 15101272279)) (node (lf 2089211) (lf 846759203250028564) (lf 2089211) (lf 2089211))) (node (node (lf 846764701211852940) (lf 1135007170716205110) (lf 936857581124190278) (lf 846764701211852940)) (node (lf 14161584323) (lf 1144014369366573110) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 1022421580024102948) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326221) (lf 936852086653059094) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581639) (lf 3539277) (lf 990910676015448096) (lf 581639)) (node (lf 1400971) (lf 1026940570734198874) (lf 1400971) (lf 1400971)) (node (lf 44535523106831) (lf 1035953265466703948) (lf 44535523106831) (lf 44535523106831)) (node (lf 811051) (lf 140754334302278) (lf 811051) (lf 811051))) (node (node (lf 13892722831) (lf 3252619) (lf 936852088397889584) (lf 13892722831)) (node (lf 132503030833297) (lf 126456051843126) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 8486529217773582450784) (lf 14698569923) (lf 14698569923)) (node (lf 141303419347153) (lf 1153035863212032012) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825410069) (lf 819749699107340332) (lf 999907981544636486) (lf 3825410069)) (node (lf 34638576115739) (lf 131956831289446) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510733439131) (lf 124804502716436) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 990888684977258516) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11208532131) (lf 1135009369605242938) (lf 1153043564356943952) (lf 11208532131)) (node (lf 1026930679425286276) (lf 8265123229802647207990) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890961569) (lf 1022425978204897318) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293463) (lf 1153035863883120662) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1187975) (lf 3211609) (lf 972880884611612708) (lf 1187975)) (node (lf 103915460059277) (lf 1080987063388209157) (lf 103915460059277) (lf 103915460059277)) (node (lf 113813078204559) (lf 8412724217184495861838) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056363) (lf 15235514472) (lf 2056363) (lf 2056363))) (node (node (lf 11879456911) (lf 3506559) (lf 891809490222497840) (lf 11879456911)) (node (lf 12685090995) (lf 688204) (lf 12685090995) (lf 12685090995)) (node (lf 52232641470535) (lf 1022398488668962828) (lf 52232641470535) (lf 52232641470535)) (node (lf 974899) (lf 1153009475066789902) (lf 974899) (lf 974899))) (node (node (lf 50031738707987) (lf 1008900883457245228) (lf 990899682912272446) (lf 50031738707987)) (node (lf 9224227823600260169882) (lf 8265069181109560524844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 140752723296278) (lf 1826911) (lf 1826911)) (node (lf 1153061709118423230) (lf 7969930269934786052116) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 125905692598437) (lf 126452897726540) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044291) (lf 1144016568389828666) (lf 127008023044291) (lf 127008023044291)) (node (lf 811075) (lf 124806381764656) (lf 811075) (lf 811075)) (node (lf 3326245) (lf 1153025968546758682) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326265) (lf 846777895753285664) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 1135020364721520718) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 8855446063959214129210) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798918) (lf 118759873077336) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812062219) (lf 3457381) (lf 1153022670817132582) (lf 1812062219)) (node (lf 16040468647) (lf 1144040757645852679) (lf 16040468647) (lf 16040468647)) (node (lf 62128917192721) (lf 1144040757645852756) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135039063399366828) (lf 846764700271378444) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 12013723795) (lf 1089620) (lf 140750106329144) (lf 12013723795)) (node (lf 31339772698647) (lf 15033172052) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917328870719638) (lf 1022399588314824718) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17248755897) (lf 990906276760911886) (lf 17248755897) (lf 17248755897))) (node (node (lf 14832328845) (lf 100064618512438) (lf 8191291225207982391364) (lf 14832328845)) (node (lf 4228325425) (lf 8264979114614571089974) (lf 4228325425) (lf 4228325425)) (node (lf 140202699579599) (lf 1022425977802244128) (lf 140202699579599) (lf 140202699579599)) (node (lf 3383707) (lf 7010501420816051503126) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106501) (lf 3293509) (lf 7305793446681575456800) (lf 106501)) (node (lf 1400875) (lf 1008923973335646294) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 1035945568885194828) (lf 14698504331) (lf 14698504331)) (node (lf 108807456308923179341512744) (lf 1022431477776384068) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887797105876965343236) (lf 3375473) (lf 999920074696146982) (lf 9887797105876965343236)) (node (lf 3288703017) (lf 126455380754476) (lf 3288703017) (lf 3288703017)) (node (lf 8855446076609906933904) (lf 9372026971011221946454) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2089199) (lf 140750105968652) (lf 2089199) (lf 2089199))) (node (node (lf 118209782145171) (lf 16107044869) (lf 882809993186279486) (lf 118209782145171)) (node (lf 855784546461073558) (lf 131956025983066) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272217) (lf 140754333843470) (lf 15101272217) (lf 15101272217)) (node (lf 1711436586065756268) (lf 6789122476433113088020) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 990895282450497676) (lf 927843786745823290) (lf 140752253927494) (lf 990895282450497676)) (node (lf 8338874188302428700867) (lf 9371873831031705026614) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212121) (lf 1022435873675477028) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260687) (lf 140750106050582) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3211601) (lf 140752253616160) (lf 1630343)) (node (lf 26941055131661) (lf 1080983764853276677) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929465414) (lf 1144040757645852748) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958125) (lf 124809335406672) (lf 1958125) (lf 1958125))) (node (node (lf 1140973581) (lf 3375485) (lf 103365905023024) (lf 1140973581)) (node (lf 3691405347) (lf 12482871354) (lf 3691405347) (lf 3691405347)) (node (lf 64327403610181) (lf 9298194964217533874272) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011731837136) (lf 140746884448268) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5973155865) (lf 94563100622853) (lf 999913479102775376) (lf 5973155865)) (node (lf 11585104751532957909018) (lf 139654083887216) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245001371) (lf 1022413882503069718) (lf 122610245001371) (lf 122610245001371)) (node (lf 69826438225983) (lf 990893083023835156) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8338730055520019054755) (lf 5637767175) (lf 999917871512141912) (lf 8338730055520019054755)) (node (lf 56630151012419) (lf 9371954895824997842998) (lf 56630151012419) (lf 56630151012419)) (node (lf 141302345441489) (lf 124805710676006) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244315) (lf 140752253534230) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1187973) (lf 3342681) (lf 7231979450987862016036) (lf 1187973)) (node (lf 103915728511117) (lf 1144037459715145824) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092566125297862) (lf 9371972923417646891086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194661) (lf 140752723886174) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940557) (lf 9060319237) (lf 8191291214212866113584) (lf 14026940557)) (node (lf 12685041813) (lf 15301640268) (lf 12685041813) (lf 12685041813)) (node (lf 103367511405016791359471638) (lf 1022407284762116108) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 111830139851395718072385586) (lf 990888684574605326) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1270064576834265106) (lf 1035922481221517356) (lf 7969930293024530235454) (lf 1270064576834265106)) (node (lf 12685107373) (lf 1008900880974118956) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001999) (lf 124807187480602) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304359002337) (lf 1153035863748902932) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1368103) (lf 138547525812300) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 9371873833230728282170) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859779) (lf 124807187726392) (lf 1859779) (lf 1859779)) (node (lf 3309863) (lf 120956614672410) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 828750299346173984) (lf 1138823)) (node (lf 3288670245) (lf 119855827861588) (lf 3288670245) (lf 3288670245)) (node (lf 972891882211819716) (lf 9371972912422530613306) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 130857387704518) (lf 122058407960670) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 9597722763) (lf 3424615) (lf 7231979452087373643814) (lf 9597722763)) (node (lf 12819194023) (lf 1135039056553410672) (lf 12819194023) (lf 12819194023)) (node (lf 101553901350691461164236816) (lf 8412697199984778100822) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211023) (lf 7010501415318493364236) (lf 7584211023) (lf 7584211023))) (node (node (lf 7748434236364146507923) (lf 14362402902) (lf 855785091249979448) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 16912449620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 1022413881966198798) (lf 53332287348761) (lf 53332287348761)) (node (lf 1769656) (lf 1153040261392826382) (lf 1769656) (lf 1769656))) (node (node (lf 14832378005) (lf 1008906381149601846) (lf 972885278631592004) (lf 14832378005)) (node (lf 175926021652528) (lf 9371783759039157452854) (lf 175926021652528) (lf 175926021652528)) (node (lf 1144037465621479630) (lf 1022439171941974048) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260681) (lf 7305703369191469744150) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1155205) (lf 3227975) (lf 1153029267484344352) (lf 1155205)) (node (lf 3959775243) (lf 1035945571099918422) (lf 3959775243) (lf 3959775243)) (node (lf 12249124497688531386436) (lf 1035947767908483148) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909421) (lf 124807723941956) (lf 909421) (lf 909421))) (node (node (lf 11611021453) (lf 3482023) (lf 7674674293757002055728) (lf 11611021453)) (node (lf 7583703057) (lf 102266795671606) (lf 7583703057) (lf 7583703057)) (node (lf 6107603027) (lf 8855446081551400173658) (lf 6107603027) (lf 6107603027)) (node (lf 62129454063665) (lf 1153025967607234572) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963870386017198214) (lf 16912449541) (lf 120959031279678) (lf 963870386017198214)) (node (lf 1405154423445192728) (lf 126458870415456) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 12765696389844703002650) (lf 1022413882368851988) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1711436586065756268) (lf 8191075026037589147668) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 6509830161) (lf 981886979388424197) (lf 990910679236673616) (lf 6509830161)) (node (lf 46734412161093) (lf 1080963973643927606) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025179345) (lf 140752723410980) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227925) (lf 8191237156723686408214) (lf 3227925) (lf 3227925)))) (node (node (node (lf 204805) (lf 3375445) (lf 7231916400593078714404) (lf 204805)) (node (lf 11068532859376786292772) (lf 1135026961925505114) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 122609573945547) (lf 8043744299713359953998) (lf 122609573945547) (lf 122609573945547)) (node (lf 1941675) (lf 140751447810128) (lf 1941675) (lf 1941675))) (node (node (lf 2214731789) (lf 3473789) (lf 990896383437815856) (lf 2214731789)) (node (lf 1532083) (lf 119859250413626) (lf 1532083) (lf 1532083)) (node (lf 12544308436063486623764) (lf 9371981942711529554020) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1153054011731607728) (lf 7305586271203111387150) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14563877015) (lf 94563637493765) (lf 999917877149286488) (lf 14563877015)) (node (lf 105016045559987) (lf 9371765739143089799212) (lf 105016045559987) (lf 105016045559987)) (node (lf 9224371956933029609626) (lf 1022421579084578838) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093884496544365527102) (lf 972880883537870868) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274378863047984037892) (lf 119852807847943) (lf 17181671528) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 9371981917422762115126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8302034753247350751392) (lf 124807187660848) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244321) (lf 7674566195271317061658) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1253521) (lf 3473755) (lf 990906278237306916) (lf 1253521)) (node (lf 130303739076749) (lf 1080989263820882020) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 9372081009808703979598) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389501029) (lf 7674485122781442850828) (lf 8389501029) (lf 8389501029))) (node (node (lf 7674638256168252850316) (lf 11543830572) (lf 972874283515314224) (lf 7674638256168252850316)) (node (lf 12416491669) (lf 17046683724) (lf 12416491669) (lf 12416491669)) (node (lf 119311441748119) (lf 124807187365900) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 990893082621181966) (lf 1859763) (lf 1859763))) (node (node (lf 12550627467) (lf 1135001673023848492) (lf 990910678028714046) (lf 12550627467)) (node (lf 2072765) (lf 9371909854331165917228) (lf 2072765) (lf 2072765)) (node (lf 69825364451415) (lf 124809334964250) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249050865) (lf 140752253517844) (lf 17249050865) (lf 17249050865))) (node (node (lf 10847144904496058220550) (lf 113258758045774) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4899528773) (lf 1026922976333430842) (lf 4899528773) (lf 4899528773)) (node (lf 64328208785445) (lf 124809335210040) (lf 64328208785445) (lf 64328208785445)) (node (lf 3375405) (lf 7010501426313609642016) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p36895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a52391c723138f010c0228e7b1b8217f4721472381fa1c6c11a82b5261e022c92786630df2188402b87050cfe1c6c19c872f0e461ccc6ed89c715320e1c1cf92b50e71376e73d8ddb0c2a393a98ac6630dae4c4e20e8718a62303ec045466f8cde38a2987c719261b05ac38d466f8cde1c6a985c3d9141d4c263d388d50f914c1e2ba8c9e949f2944527808aa5ff01b40ef92618fce1e6a1e9c04507a51e7e3cf8125116a1f02719c52b00da49844394d13859e022a337d2ff0cc61b6436b871901fa10740b58e7b0e5e08d4544873305f637041118d131c6619bc1c389c48cdf19bc331924f01164c1602882b29a270a641498d371bb607249828d13035a39ca982c049006e023c06b80c503c21ed43f4c8cf0fd12a265448a8d01154c0e078808aa3e747cc1cf530182d6022a97fc6f90e360bec30652fd84760d6297dc2c70d5a0aba39bd1f50e0e190c39b52f989920ecc1f952f7866e0cbc08a815d02754bd6398855f0cca1dc2979d2d30ac219cc26884cf0492091401951fb86ee47ea978c18b033240ca94fc72f0d6e4a7a411c823105e220a977c72b07162232913c5b3244e21e2976c0f9038d21a64688868a5d705ac11a92e981fa022a973c82f1045228645f88a0a4df1cac1c5926ea5cb0fc430f52e391ca20643adc7270eb61bbc1aa52e1a456235a96fc72b070a49ba96ec4c50ae214f296dc0fd0972022416852d991b62222938c5ed24e14b5e38586a10eb14b5607780d2a5a719a437e8560a5170f6430b487b90f64a2a968c73323d60db48f682eb05da4a4a3e9c8d30fa54b3e3f092cda4c201b28f5c7330ce2094412991ea9023070419f87df119e204240ac88510294b2e26284f48f2f1e5c3ff48b38d3a1d6232ac8b30ca94b26354876aa5571a3c21892aaa58f1c94386875ca5231ccc38082eb05da4a442b152c58e66159c0c1855f0aba19c4380836e8f231e4446c52c3890e1b1293fc729084a1a1493f52c1849a19ca95fc73307221adc3b852bd91ce21e2945c7290a8214fc324928a8ebf1c9c3af52bb87e2479a95cc6a50ebd0dae399836aa56f0e8c95ac8d911b620a2446c70f0eb921ee39288e511d21e5c3c888d710f64ad23c9c79311194ad62a0853f0c861b9c39b52b3822a0502958c69d0e1e1d62957c51b09e94ab634292a6a5571aac33952a9886610bc01952a78e4e1cdc952d27325471c9c38586a10eb5186e2f6861a8c4f17d435883f10c4d4a8634287418e0e1d0294fc3910ed94a761c9876c915f1e5c457865491031e4c440529b8d0a4a662c08727252e1cdc46b879710f2239441652978b0210a435287270dc61b9c3ac84b50a794a5646d887aa52710dc948c43500654a3e3ac84b5896a21ea946c2bb0d85227e44f88eaa5171bb43ac52898bee17e401952878e1a160c3ac528591be212e45f884aa507236446d88b8a50347c445b527f91d21e4443d88e50f2e235c39b86e70a7949f634e927b8e4e1d6a93cc2bb0d8949de2f986910c1949d612682aea4e74994472489f91a2227a458c8b10ca949c61ec861a90d7228445f886aa4df0b541aa526d897a13ca3acc7270eb149ae29e844524d321e44738846a4cf21e4932c8e711ad498e3598212a4c322d43cf525f87560fd292ec7bd02f323543ee417789921572089c179001a05da088c11302221c0a92dc005000e05ca92cc2df06cd495e16e8330a4ab1c04287525389f61c0a809d253200e08a48095253844a089c80f50438082058c045461d8bea1874339503d839e07d21e6c5f30bee0f3281cc22d04560a1281bd039207a101c825446d88da410c1ff903c88db10142059036876311b41d883f2a073103c2059038a497090c92550058432089c8025251807e09fc0604ffd844e088c7fe524f80aa08bc045524d8d6e0e52283c5070e05492e35982aca493416c35f904ca48f09dc16852459e861d9c79f52438e5e1c0a920c18703160c2291fc19b247b068418447e791aa1f9a91cc22b24710006007800103ba1a0c0f0523b82ce071a91cc055039e084a41dc8d310751cfe3cb88d70e7d48de39686910e9548d691a873f11ae1e5c40c88c306aa193c37b52358c82191437b83552467231c468881ca4171cc42c3920aa46301fc29c522f897a146c279522d8d7212028fcc4c90e6247e42b1843507e948ae4738818a45348442d7522791ce221a25ac79111d112be2578083096948962428423088947a68f48562a44744dc757843d2275488616f8308a43f21e425f83c30f2e217c26d521d81620764145521b8e5a1a541c0874aa433146c2d752178be6182a1b5c36b0cbe1d4290ac7cb119e1ed2416c7270d4a10a43ac86ed0a791e563ca882ca427106c38c5211a3e2221a907c73d0c8a0d52906c73109921644905c4310ab5481639884c90b2210c42b151ff8e4e482a40dc727240a1e5c46b91ff10361e44474920b8eba1d7c371863f0e7147fe1ab86e923fd4826474920791b6206a902c727103223941ab86ef0eb9480e1e19146a40312142d751ff86b2191439c51fd8e4e21e443d87970f22235c47487370c7e1d628fdc24706d547e621884c90ac547de32a88e91163236c45851f58e5212fc29e51f3904e47c647388e4a3df1a1c39e51ed8ac21c041b651eb8ac247a626784d10065479e2fa86b30422189a8f2c3b107f5478e03f808505a1) (ReplayFast.packedGroup 6 0x22a639291ee911b1c9c44648a781ea491a1acc72b06b118062f58600824700e409141df8076077a0f0c03b03c1077601d81dc878f00f41e343c5807a0f121e4c03d079102e601b80b8816b00dc05a40b7806e02da05dc037017504ce02581328263012c098412f809604ba062c0490189031e02480c68197012406541ff809a07fa100c04d040107f602681fc840b013410241278072049a0f1c03b03c5080e0268202824b00e409243dd809e0f721efc04f07bd0f6e02783da87c7013c1f143e1809e0f823aec7270eb9200646d88009093236c424489391b6224a3d1c8e70f452276473889c802f22d400b47eb916a1faa3d5c8b50f55223e45a88a88f6f22d43db485b916a216a420c8b510811e36467878c907f233c4534835919e20d23fac8cf0fe91f2e46787ca8f7f233c3df482f919e20fa404c82f101121964478864909b223c4264655917e195244ac8bf1179218646888609073234444a4825904a20e2442c825115921de412887690bb209442e4845904a2112120c885048122ae44288aa9017221440547f7910a1fda3f6c8850fd91e2e46a878a9067235441947d591aa1f523c4c8d30f111fc646987f08def233437b47fd91961bda3fdc8c90ded1e8e46186f684831ff412047a18ff60902036c7a300d91e6e3d0806c8f331e6c036478f8f3201b200bc78f002d1e363c680168f171e2c00b539187861a04384844701620a2c0ec8606a5731c9c95c43558e560d521aec72b06b90d5e395835686b71cac1ad473d8e4a1cf23b0c7270ec1150639485408a8b1ca42a2453d8e5214f229fc7290a7d150e39485428c0717ac30146058bd61812303c5eb0c0d4dde02893768f4f014c3d353378e5e4cda96ac05125a919be396866ea5f3015c97c51fb8e6647ea97dc24325f54b2639792c8a4c70154931525f80ae497a959c05325654a1e352928682ef1cc40bb52598e6649621d8c057076140f6115903ca4a303dc928421380aa084a1fbc05707ed0fee02b83fa87eb015c1fa43f380ae0fca1fcc05707f1479602b91e48edf1cbc3b7476d8e5e1db23b5c72f0ed51dc6397877083eb010c0fa455f8e62157a2aec7310ab90dbe399836e8ac71cc42b1455b8e62156a2b0c7310ac11d36396874c83af17e40eb43b78bee0eda09dc053027504f6029813c8283014c0a0413f80a604fa069c05101a5030601f80c08273014c09c460d8be61832307c5f30c1d18962fa86248c4717d431146218bea188230fc5f50c3d0f2e02283ca87a301141e843cf808a0f3a1b3c73306cd0da6399836886db1ccc1b646118be618423a8c72d0ea11d3e396874e8e971cb43a547498e5a1d229bcc05126f130463928c10a6e71c949b9538f8d16485a9a2c68f26894b4e39892d2879b01141e647898f12005a9c6c5c30a7102a60548672a71701b409187bd0f354e261fb85f707661c0a9c3c703023e4dfa9c2c66b04a609443819383899613340195381a05a456c2d69160a6ff19ac9bf532582a200f4992537f8cd202bc9445089a11242f418b8f9ca6fb40b488b839d21b14dee0dc81b30142030230cc6a10c314de6078846126ef02a406953358bea084499a4c118e521cac6085375968615d459c53738e521c9c66653718d564b962fa92e4a6db4db49b7c0570a2932d6211848508b10d1e385870d19690d161a383448c17484c305536d8a2a14441d983f4a6d7179c993c535264d4da60af815d0e390d161a2808aa5c7014c02a83368e7f1c9439f52d9a3e2224246cd2d911b1206639292e28f2f1e5c40c48e591ce239495153678e0a19fc39cc7250e714d962fa933493170e241c3898a91fb011490b892d12824d149af93430e4a19fc382873911ae239c40c890111fa4d1c4824805917e20129b1c42923e94d861ec8e48a6bf0dcc9aec041008648829adc7d302e51cee392873aa6b31a1c953535784d219ca9aac6a70db14d4e262857f0a7d4b8e39c9265a4ca4b8a9a8d3512285214e45f8852a6a317f489b534f8afe1d629a6c041007e006c00c81b9035e152c0c2473f8e7e20629a5c8e30f2a0e7a992c4d926494d2627e8702a68f08ec96f5345807e010c1638243050d48ce91986f6a6870104021934185ba0d0c183533f842e375a990d32100d94cf6148829906dd4cee036932101754ce635584a50dad4cde354876ca66b1a9c310487990f2239c44385aea66749a421f4897917e225a064c0490191185e35086168f3b233c3ce806c8fc721740e088250fc54986036926103b94cc6382867f0bd60c1c0ec86030e724cbe44a88d111b94cb60ae808aa65739ec294532990da1f1e46987c6a64f14dc045472382ce1c8a462c8db118a1bda3cfc79f00d9393e0e08e4f0f954c96992812510de1ef646a87bca64b1024295532380da02d4990cdc10f353196081813098c331842b885730aea3192630cc6118e615f46554c618afe1604630531f98ce160c64e531d994615dc6364c5f8af215ec62f47a782be04e20bcc1790f4d4c6e5a883d9161d4c6629b9317895a022a98ac05100aa0ab2406c8d11019231e46888c70ded21c64678870a61f1f6c3d8c8d30f6139ee4388e4f919e1f7a721c39505552e761c383891739376e42b8dc191aa1e9a4e3c1690e4703e4045466f8cde4c5437c86630db21b5c38d930f046a03f439189c70116493c02b86211bb6)) (q (ReplayFast.packedGroup 6 0x4a4182553f851a0a240f38249006554f63148600aa770d0c92b5539a5021d62a9bc61523bd50d63499434a8871ccca215535a5021b02a99c4af097203c42405531827a54be08c81170e0554b600a800d089e031ca95c3db0f7321143dc55298d660aaaa93c02d02b6082c09c551baa361e3aa92c4d929e11f8e07387e30931548e175825106d954161ff83a9024a54141e255218c2a07faa8fc7df0381547630a81ff07c221143fc551b8f8e04baa8cc03701c61e3aa8bc0df006e012c081879e901721143e8447f82420c1a23cc47908fd0b063cd880b05811f962d691d88c5f0874026803b039218bc0ff87f10fca1e3c31981deaa2b53cc3f25513878a20943d7551181fa12e2a87c0f7096d543604480850a71542e097801303f95426a828124aa0f1ea405b5505904a1f1297fc6bf23c118be01d862f0c524bfaa81c08f01721e943d880c4aa0310143ce54ff85ba0cbaa7ec6b304221882a7dc65d0ce20a12a7cc6950ea153de2808538a9eb1ae423e54f38fe207faa5cc0eb2971046e08d8702a9e3040c09254ef8b9614e2a76c02f079553ae091800d016953a61928702a9cf1ea405a54e5820a0492a71c4630a1a0fcaa70c7c929bf1ef409254dd8206536e09287bb0f8e22faa6cc20129af1fc43f247c38fda1f0aa6ac31703920802a69cdc10f655346349867304da1832a47c123291e04c2a67c10702ea04c43e587d6a99b024405a81750fa61e92a65c09f01d6034a3add1f124561d6aa64c829104e481c8f8875aa98f1bfc19954c58e56530c32a881f11da1d6aa61c6eb0de6530693d94bfa4120d52a5ec23303e952ee0a394a9020e1ed43e58130a973027c06054b789921442a5ac4d30e0552ce8af91530b564092a58c5790afe32eaa57c63f24f552b63778354a957041c09754a9812e031aa53c327027d52963cd88ab0c79528e26284bd191552869c1851085430a8433952478826491aa4fc1c903b9527613981f4a60f32c49838ca4a9371c1495354998ebe48442d9549787aa13e2a31c73328c551f6172947ca92b12f426f549382b604faa48c123291f1ef43e4548d856a02c4144548b86ea0b7c3a5865f06d952261728330a90f0934a23548584464b32a41c70727655206340944ca8ff1eac3e0547d871a51ee126836ea8f310942235477a59a21cc29343798d2a0de43a5543b85ca0e34a1d54758e1a1d72a39c211066d51c6342873ca8df045409d546d8dda192429e543b849a50eaa35c34328bd51a6123837706cd519e47788e123fd2fb65fa848517d9519634a874aa8c70b9438154618a321c62972c6b125c9517e16e8304a8bb4ae45fa545b8e0e1cea464c6b7119151661a1871ca8af0b741a18302a8ab090c144545384860abaa28c2430ce5513e25f853ea89b0f0c303544b83e60c22a24c37305be5022a23c37324b151161b98368a8870b7c9c29258a8831ce4939875ca87f4e141b653ff8d624ffaa1ec64d0a7950ee1b7819906cd32ce3898715196550e60ac8138a86f0b7c1b6543583e61832a19c5ed0e26231a1b4c2df06d150c63ce87b4a79717b438993caa55f12f4957542f8ce20a22a16c2d506ad50ae0af813ea8531adc3b654278c8e1d62a12c07f0971508e16f8304a78f0ddc9e3542182b604e2a0fc7bd0f3150760f986930c21506e383939b24ce47e2a0cc18325a1505e34a83810ea1505635c8672a82712f426d54118e1a146c3ae92110b61503e1238366a81b0b7c381540b8e0e146c39d88d90b615026126836ca80f1c1439c5405848e4962a01c1e70509500625f93f0a7ff0fc423b53fd875e0f2a9fdc6af0ed547f68fe853d0c8619249fcc73924e61d629f8c7070e6e47f429e88e927e14fde39c93f58c7e1d629f9d1f10a7a4fc63248758a7df0f5430f53ed910214fa9f5d2730e714fa6359861ea7cf219447053e587560fca9f1d39b090a4e569ca88e0a7c31ce49efd2e106ad4f76340851b0e1212f41e184db087e212c43153db8e324f6635784170c3d4f5e2b58748a7ab4134822844f1ddd4f4e94a853ca7a30f14412806ca79f1a443a453cd918a23a29e5c8810ff94f263489216a7730f0c9dc53c7848e0db29e2c37306d94f0e3cd87f703f94f0615782b10496084a9dfc4f310d221f29dec21d0f394eee1268366a5171a0494553b9a63247e29dbc1f306054ed6474929523f14ece34387388e6f4a543c88736a7630f0c28d84bd0e12136a9d7c78b0f654eb609987c70f1d4eae2b5874ca753029c96a53a7814e034a9d2c42511594e8e35b876aa743136c9cfc86511314e762b48748a7371a1439c533b88624cea9c9c68527264e669338738a72f214c43f53958f2616ba9c9c4c526a7109429e533d8d6a163c3b5533b8ace156a998c4290a794c6626d886110f94bf60178138a5ef045409c52f3884a150296ec5150a1e133409c529d8b0a13242ad528b87861802935c6b50ed511e63328478a48f0eac1fb520f8f121e3a8fcc42523e947be01b933aa3db1c9499851e98e624bca632c72924d5239e392923491b71c9490748d589564c62469d2e325ed1cde392873691a31cc48f4460b8be6182a467c7112515233602b91f891971ccc8f6482d8b0220b230cc5ed0c312326397929c91871ccc99e48bf8096319230bc5ed0c2d1c8e11a8722917b1c9c9a948b58e564bf2456c72925b9) (q (ReplayFast.packedGroup 6 0x23c062568787565a1620983caad07106c29c568181c610f405b567f812202dab34c5972c75216642c8857105e3704b34967d88020f6a727c1471c9e04c2b3dc1692bff03b40e354e1828a5384aff5679811e035c06356778d161b62b3ad52f02750cae1958702ace71de499b5671882e0fcab37c4f107b559b6086813aacd725344a4808aacd3004405b5501809e5402b33c2df24a5599600d80210115598e00c801f011559861788702acbf10042268498a9d73704a75565daa5e58a2b2dc41d2cb303ec258565785e61c0ab2ac3ab248e0fccb29c6b10c4159460a694e4ac9f028c0528672ac9b140c235564b883a057c2818538ac93113c063564781020224060802b0795591601c879eac8700e40a8840d0f3d59061d4861507b902e6047843d017111ae0af946e88c311842358672ac7f10742eb84b8ac7b1f643d580b6ac771ad43b856398d7211dab1bc597257d58d61c3823b0eb558ce2cb926aac630ebc1e8562f8d164ce2148c291053a19cab16c4ed026158ae07b80a501810996082812284bb097432282649cf7070473d8524ac53057c281813aac4f013420286150f3658963fb8200ac47051c0838e4f025d588628481190275587e08a87a6ac3b11cc1f95231810648c2b0dc21703920782b0cc473274d53760a294dc80072104966800307b5585e0e0925d02495856209847327c9584e01e84092599584620c83caac1f025c062560d8732382281cd03905260cc4109560b9bbe0e746fb56039a0e16b468455f7814e4a22abfc0d9297535166be85ad1af53406b01869507021d2c3b9877f0f0219acafa87510dfe17cc2fb856907a257dcb05828b1a02064c17f8129278e35146af937f2a2f014c02a94c69abf0a6414a832e9a8b35141ca8d5f1c11399e25f957e9a8b0e546a28e089a0306ec37f85f5035e0c14a358717069648e497b8e672a2e4a240bf8d00aa2f05ec680c3951a024d866a28d5f95d60e1456a4d45870e4d82680d5f91a8a38c46808e2b1c5e372c6af840b09b2545a9b0c389157d399e33086690dfa01d4028805700de12e423d85130b32399c9b0560b8be617dc1e895f70dfe06a41398308abef19ac1448285032e06a4afb560981b234aaafbc6ff060a0ce4afb56038d2a0e043a8866b2c06068c144960301f21a541c087510e961e0437f819f24760c12b03d1f10eb9581669c81511b35580e1c08d8e817710f407180baac030514affc103025d57f614c8d26abf7225443f55ed8bfa36b2af4d5e91c7e101c72e533fabda4cfc6de55f982aa05346a555f7abbe17d42fc8e231bbe37dc6bb8d431c1e089c0728233029a041420581230f824b34026804b1b9235741948212a6c34d8453b55f5808600fc14555f381be57c604880b4abdf38542d68e18abdb088c10e8da4abd700f401d8db0abd3103c2058e36a4c3072493055e7887a47baaf0d5e10f31579606f80e71a0d578e3ce87990f5253ae3de94eaabc31ef409355df807200f46a355dd809a012468e55dbabb637bc10c8dd6abb7089c10e8dc294d701345358dd6ab67105cad955d99cce366c6cf85a71b31399e7338e530b52396a733c5ad0b56399aaebcd4b0b5a3522aeac7cd0261574e082932486b7195440f835aaba3395c35f8deaab9f04c49948524ab9b037c04880b502f305e40e055cb88021e62ae4c5fd1b29571e0a38130ab8b013c0258d62ab871bf42fa85f70a26144423183f4ab83367472b85ad1cc956fe3298542ab7b365426c8d9aab7711a4a6555b98ae256de262853eab6356c46c355b591561e6aad9c5f50bee14041fb55b18c2a365a735ce6b1cc216b46d155af8832569aad6c5f30bea324c64c8629192d56ae701839d1bdd36a66d485fd1bf556a66ce8dff073a37aa535c5f30bea299c535862914e1569e07b84b8ab4b03dc25855a38fe21e3aad0c583160d4d8633086690dfa17d4029805100ae29b428b8481146e4d845045517843a545a98fc75318c24c7a702cda31c0a0e746f84d6b9c92399c2768d6aa6c3160c9b0559f8eea4b22acec18102fa00caacdc57f0aea301aacccc050af23032ac8c04b2b223b8aacbc6570cbe0abaacac84110e5564e1d583ceab230134779804f1e2a34dc69a871902be1414a9883290e35563e218847cab1b142c38143678fba1ef409142eb845e084a128c2eb04a20d9a75aceb520e6096c86a46cd8da61b3433952918e024a42129c67104a2094c4684601878618029f8c4bf0b024fc2ac5c70f24f556263db87d8ab0f1a341ba874a8dc31c3426291fc8dbf1b8432b86de919f17b4467558582b604eaac1d2670a85560639c9267266155fe43c9330aafb4ecc941928caaf7164c3b85019a01640bc1cb9018a523158c21b9290aaf31324287557787e2143a9a7c70d269d4b462aa92d0aaeb1a4c1445573a5ce23c493d41778b0a05daab8c43108ed55be3ba874aaadb0e2493d556b8c521a6c9465569a4f6192c1aa55678576097a946c67d2519559632783531189558e21f84830dad558635386d6aabf4ff41e583ab0a1d557644b887e8c03180421f955b909a2262909d21307a555662c4876aaaaf1a741c394c4aaab0ee421f55539102238439e55518b2a12baaa7c72f2a9b0b74381554b85760e7aaa4c69d0cf6123c360554783e61a4c1424893912622e2aa2c1692a8703ec0e3554185c6) (ReplayFast.packedGroup 6 0xb549a3871524651af61e187090bd6109433d88971096195494586bd087d5ef621b84352dda00ccbddc1e706055ee61cc900eaf6f0e14a1657b5802e1f32aadd55b28f11ff626d88650ff95ece2f686a30ca95ec62648702af5f1614abc57ad85d200cab99c6b90862161cb9c824b2e655e8e34f97a2af571ae42188672af53084419957a7873a40aabd2d39f09c55e8e24386c0af43224c360579fa97206c2bcec711118d5cd61709734af371abc31057998852150ab9ac2452e695e5e15d83a2af2b092c10681d6af2702b408d8673049e0612baad75503095e46021803f05055e3e35b83930ee110ee21d86c498a719ec33b8c52af1b00bc0c2578b8846111abc4c0f501815e1e0c7828aaf0b079c1455783831e0bfc1415781822a5afaa02c2e528d14b0e1b89404a5231a7c961425384a64a441b6455d8aba157c380867106d951ee1c8947aaef71c241e1977b2eff12fcbbf5391912e212c9c8577f884a150abbec7a311215deeaae8606aef30eb41e856cbad960db29bdc1b901ea4deabbbc87f23f15dd60f58032ad8b0e34b62577396ae0aec55e5771875a0f2abb7d6870c1d5ade20796b6aedb1e04ba6576b80ae0fbc01957698cca158abb3c2312ea15d9615582a90d724e9abb1c15f027554a61089528a037406c1cb839920195cceb99855aa1830b44157501ba1820e6c80d5761897e150abafc0fd05a15d761da84d2aeb70aac96a82b2a60b0154982575984160ab2babc67d04c15d5601584d2aea71ca425f88c4aea303bc168574f83b2183aba6c77b16b15d2e1c4958aa7a74d3c262857f27a623a236ec68f0db9500e1229402ae93057409d57478d661882ba2c24d24b15d0e2c693a2ae831ab4163868f0db15cfe38791f1245649ec32592deae7b092c10581d6a5271c0417192930ac55cee2b39739ae6e56742ae855f09a210dc0195737899e10d42ad573583ce075ab99c6fd0ce55cc616f93c6ae5f10d421b959d00665cb609481b286b71cac1ad572b8ef61db2b94c73911ae48ac1c3870f25be192c9f5570d91ae192cb86572784861a3c33957258ace5062b91c80911c55c8639085d90dbd4fae9f5927aa62f12ac98b5711802e1f640ba543f8e6650fa8fbc72723ed02b633680acadef19e4b88485981c62162a6fc15129bd589e10e96268007013c0015617829a585aa68c5f329a150462bc9410a70b1ccc9c2538980ae4e22632c42518c955ce3879572adaf1044b7b54138e0e504ab4dc6792dad599e3999666a977041ca5d4e4f820e393aacdc1072d3556660a381c0aacb566cacc552d81ba54b2328c6512ac94b462a392d0a987191ca6153b98e124ee2b89c2d52e25562e34e958aa623014c988571f829e0992b53c0dd2d4d592606e9648ac83102cb20571d8be65532b2ac4132ca958b60a5962c8173037405c571b829a0492a92c14b2a49548610e9520ae3308840ee570781ea5c1ab66c3752d9959b60ac966cac9716fcb25565b8bb2596aa4fc217293d53fe1a194fe919f1a8c46757178d165582a71c41529c55276118949ca94f0574a5346198e16186245fc145117d185e3858616914f08d4453559180925642ac9c4132b255c5620d83cca7cb104c9f2466f8cb619ba92fc41324bd40f6021903caae70e2cab9926eae2708ec1c58354a3ef17b48fb92a2815b046c0568184addb0b8cb765711a7d6562ab87c2c728a91d3e1c0874eae1b48ac1aa570b8b021502b84c4b50ec1530631f864529814c0611a9300ae0f08c413982d0ae0b1ae4a65559589d2169cb8295950a495c16274844d07b55c0e90b81f483bf08742fe81c903bd5c061ed8011018d0a9e12782a701515bfe0788469274d5bf632e847cadf714bc28a56f98d7211eab7bc22902ae1e72b7ac68f0db50f1601e88350f3a002c1e256f381ee0302b78c0ad015619cab77c0fb09715bb61708032add703dc0dc56e98a02166ab73c3ab2c215b9623496e381e212c2b70c685084a10fa988c15b26215b7e3bc92c8a81b1ccca0656dd85c20b8c95456db82fe05ec94456d9884610fab6bc2bb27665b5694186c4ada710541fa42b1965e2c442be8b3a85530ac433382a8ada317b434d88aead9f1a443a856cda4b25b2e32f8750ad9323a4903942cad8f157c2b084c90b415b1617293baaa7b19dca9e56c3849202ba78ecf1d2382113c8d956c182ea1f4c3dd54e182065382b2fc40707521134b3754f1828a53c242cd65f089a2162b5fc15d064e04e2b5ec3cb2d0e0eb423b56bb8f8a21dc29540cb8f62032ab5ccdc12cfd03163ce87b501895476069844b2a395adeada8638ad6b0fccb2983f68237047408d56b3811e035c05b426d84da19cab58c3a92cf95abe226967cad5b07240fe54bb812e03640a394bb299e15cc72756ab8042006c0b2841d01155aa620b808aad4f025cb24569b812200dc073814700961e3c3cc969b0f8e1f4c6e0812f026205d40b995f3016e13149a3882326a505e60bc80b6ad4b105423383f2ad4711cca6556a1a59a21cc294569f908a01b2b4ec83b07c150c6a1894a8ad37039c2d5804b2d334b343f081c0851b03c4146569788c2532a9c6c41702d214049c6569588360f2ab49c09101c64c84b40428d88ce034a141c2830cbe0a32b48c1332d1f202c1ef54df8a4e537c437568da4c6187a1b3c36703815a2e0d48288ad13)))) (q (q (ReplayFast.packedGroup 6 0x59f2c41c23b2ae5620625f84bd19394fbe21193ef08ad50f646e88d7118e4af4a1e587faa5e0502c3ed39b24e64a1ab7bc69d2ded61eec3d9204ab7f10c4b93435dab7e0d72977d2ef305e23ac32388c6a5c308eca4192e106a90dae1bd836ab0f70fc4abb961f0a2d52be39288c5118e23a446e94aeb0f30dd4a21582f8e521d64475982f11d161de81e8332a8c71324a31587586fe1d42c39c8c710fa14f2c38c671055d61be06182b2b0db0dfc3a55847b08e520ac35c76d0ede1ad42cd58698cce0a22c33c20b065d52bea578738b0cb192c1ac5863830210dc2b1586184165d6ac2fc6a10c3561762bf8b24b0b7499ca2758598cee1952c2bc3d1083d61560d981b901420612c29c0ed01a561462f9903d0605613e06d960eaf5b0b9cbd6481b870e206ac26c569282d604ec09924d301d612eb1a87feb0931a343ba8748b08f4b8445a58378d1260da88dd01b22355dd6bfa977485eb0bd43815845883211dac21d2072fa622c2c20c55b0332158a2aec5932f1d0dae0c1856906d615743b3874cb07f13242c98562b07b19c42b0583b83064812c1cc04300820c22c1bc6a508465312c1ac5952c7547de35091f6af4b4ed43ae528fa51e47e2acfc6812f4a5132ab1c68107861094354868d2b3e15bc8fc887f1096558ac19c88123f160c62c09362b05f231c94a943c8def1c9c37b582da9825ca2c15c67d24f160a62bf9400af8b4b4cbe28560b04f060ca3e55a1ab422c92c12c69d0cf24faac10d82115c155a625a9330903b2074ab446f7a9861bdc46392e72ad323acab454c38c9e530ac11d75311d160861c38b44b03f2d145988581160d4b0635692c0b03b45848a584d91ec5606e34393eaae4f1ab4b935819a0ae44cc1ce9106b02f1cbc35b92c0b02b060ca2258138b261dbac08c59524d547ae0c191eab01f164c3b5580d897a48d2be2c4cf09a25f14339580b85be0dcc9dd580988320f4ac03c3c3182960163428c44af9b040c0a297ccb0070dd4bf9580186f65b12bffc169038d4eee1c893ba86830b74095834106095ff6357861ea8a31a546809450aff7106c1e957f98d221842bfbc4850ae621e48fc57f5808a010c30857f18be65fc2bbad7750c195fce1c89744afe3503416f943f0c1a05fc0f59382afdf15cc9b157ed91761b129dcc4bf277109063c28240afd7073c14357e983060dcc0da57e78bda1a8c2148654afcb04dc266811eafbf015c9c1958d023d4b3e0e0804d259d5e761139698aee70ad436d52358e4a0e1416a871524695db6949973b8cd21c0a9e2c2d50e0e4f12120c77b04822d5aa34c2df270a2172949c2e125252526b76870284831dec1208afe90230b741a1953b2cda0c1a1a8c7070e4a5e72120c24110221dec1c28ad5129225341c183512eda1c1c33c873911be225444b946929fe5dcc10592912e76161c588579d897a5e72be9c64f0de60d52bccc4310abd1eb619f87ad016d4f1625e97de86a35db43bd93c50e0e19e4120873911ae1c944088b3b15fe4af4212977f06a25b44a7e8b52aaeb1e243d24811a78a0c34bb687070cf2090439c88e30f2a237c40288970ef61694a348abd2ee608ec95a83a304c2204412f546986860b741be93b728ae2d3457f81d928994f16bb6877b04821c1c33c873911ae2b541c2922b268e2af41a683952f6e16941be913f0b9a17542e8913d204244ec073815506ce57347ad81a91d5d4bc629794b6848309043bd8aea84832d7c120525b841a5d1a5cfd03d060d2e361a1871e9717437c8614b738bfa0f1a5b0c03f008206c25afc383290d261e0c19448930b05b4a24485d85be4f1240ac40f0f3909063bd824115d512661e196d8848309043bd824d05be0dcc1b68183167509063bd8aeb04822054bb6877b0b4a5ee417287070cf21ce425f88d7257a237c44a977f0a865e64324842d287651f4b62838d031606440ca92f125c63d9475d814d01be02dc3d287af0f6221740638f0b130a1b0c362840f0931261615d82bd2f9e26144c38b7323de447406783fd0689205641f82408f5b20543d6483f85ca0e34a3446c788125a821dfcb8b0c522e32120c2410ef62bfa120d76d0e0e19e439c88dd10c212fcbe588e30f2a235c95e88df112a212c3bd85a52efe09041cf83a32fa6054c0e087db0fbe1f4c41f925b16be1b14b7086c70d360f0c1df82290c712d7e246879d06762b52120c7070cf21ce446b92bd2efe05b446e88df1096225c15d82bd057e0904945944916c1090615a8425257a5dfc25f86790e0e1c9435f96e1088a0f0c1df80b1012257c43d487ad107e18e4b68823704820734a198b9f16be2f6c1bb957496c32d84a1a8c1eaf830f0cbe057e3873e0e8c207822901ce054cb4c57e1a5c24ecabefc71511cd5f7602a80570c455e6625f9798afb7109422257d983065cc2bdcc16d28f9437ebdc90deafaf073c199572586e65c92aa5c6b70ee14ad69d992b52a955f562b397d4ab470c7c19082d7009a568c0ff57d5830605dabe9c49301be1b143248444afa34c3c0e041798122037c0bc57cf872e0e7481957cda92204ba1b3c105029a0d9a92ed25d03815f2e01c803d09c55f26169836e902308840a980df10215e762f6979cae7b0b9cb9e57c78862161c2af57c5849e092c01957c3890e5b629cfd39f0c0d5f062719479024202c40d757bf8e56) (ReplayFast.packedGroup 6 0x55eacc5c485239561be0fb986eb3130574a374f61a28e3d8426c915cb16762cc03658a58e1a6292cc3c4a10bbd661635a84808c334a8c44f8618b30710541fb59818dd21ce2938c71124e125263988669086e2522b9dc7312e76158abb6c7310992164cbb6983eb2ff12f438686f68ec31c2c3b0420f841e188a964c4cf09a2197496458598ad2239e1bf874c8de717acc2c44498de21b9437586f311cd11062248643088165f6950932f290165ee3829728b2f308ec1c38819903265e437494beb2f349ec3718818b2ef0e2cac554078d02501acbac68d30d965ce44088ef11064b9ccaa52718d4649c2b85c4292e1562560508032a93719fca4d57b18e625ec2b86c6f50dda1b9c1c394c1312a5c3439c597180860104183596faa8204a4a5e9220a63b318498e5775a8262b02964c4372ee945de2d591768efb1df4964478d8f7e1e3402d8122b2db2b24bf78ac2a4c30134930596ba0ae1d9c829592f820a64bab87c68f2e1d65a633f9580b2c3658494559678b1a09043b5581587226052cb2c38727d5504e1e192a127ce504acb1c57b17e1658699792a0b2bf2c542bf8b12b2bb098c070825ea7e74af49f95709afde12d625a9708b2b72d7c3ae583d8ace060cc1e885cb2b3080ca6b949e979753f45e5595787122232caac3872959654e939875eb2a319fc3a054958a36525212cc65304b1653e1c492a315c947d68fa888128cd52b63af875d0c9652b2ca6c4d91eb5652e338846f05655b869b388dd10c2237c42584bf0786506cb7085a709b564b63be992cb293021c0e35945897a65123d6c0df037a1eb2ca3c4bf0786138a9a8d35120d5524608181452921651628d84da888f109425f868107861c9c2f5955d23f24ee443f887d112e212c32a88612516111c21f86a109c6088c20780e302a256d2aadc3c32ab65202919c72705aa48cc937593f8cee0f0cc9f92a0a66719dc1e1842523f2123c99952ef8e1e4bbac14c70d3051650e34e875eab0312fcac0594189121d0446c9218b27f4a14be1585bb0b61d02c9ec629318d64ee25f85732b015f0625f97c084eb1c3c13a59398862158ac9bc16d326564d633c8740b2675dfc93392a0b263013c026985eaee7120cbb9592f837e048c3dd87c10fa64b340028174a6b74d6c3dd592d8d52556299dc587267564ae1c3927b325349cca2d57098d4a16043ac48bd8afe5c2445e590f8852643ac93c2d5118964961be8aac84b309642235923890a108c9ee59218d52182aadad5b50c7555768fc955d2901647e35a8476b23b11dcc8dc41707ed59de34286ed0dc64e649a9460b8d1659dc38c860b0dae4bae975871ab23303e41685917822a64560538184b227113c7e759118f026362c87c6a527a5643634e93d2a73b1a343bf939ca4d71dcc935590b85764a42c84c4850aee4862c83c4850aee112c2d2851b23a6471c91898e0b20b15e438688b2b207122433c85af11b21ce2c80c7850e3163fe12597aab1fb15d4a0058fb8e1e63e62ba928eaadb1c3cab64b938b3a11da5c8cb9125ca2e4a930c21724c1542e3e587f52a15566627f8702a61f0364acc930f2c1d1e7e0a881050f3d63de07a82d0ab2b100caca51eb919615a48f558f5802e1f640b95415849a5052c79c4c50afa4cc2c78c409081a5b82c77c88b0b5d49de0ec9276a6434c84af953938afa4e4ac76c1032c895f86bf09346aa8f090c163837d2a8d63ae2128654b1d3481c9a358e7898a48d2c71d2070f224b7c3228738aa2b085ca8a58518dfe6142960c73325815136384944c96e7102c5b957ab8e625eaa370c5750dc154b6200952caf6b1a2cbda58918e626242a40c7092901617e385985ea5e3161497854518e5a5142945c7092515314e33c8c52b1971ddcc7148cb8ad20dec0c198cb119511fe19c847eaa3b0874a8e435b88460d6ac72c14d2c89634634098d0b1c715943a486572ab1638620e84b0a87b195c3a5474f8d2a1d3a320c4bf287a1ce43208643118e21f48fa58df8b1a63763b5924d0edd632604398c886b71a7c1ad58db86fe4eaac6cc56b279d635e027804b09ed635625f84bd1945634e34897f4b1a30f0cb6c58cf91be212cb6c58cd80fe12c2b6cc4852db1632e32e8750b19301fc25946c18d3e122436058c78d361b02c62c097299d630e39787030a2e49540af98c1aa5e04e2c5fc3b92791523e0a28103291d4a4633d9290a7bf4f7c39d481d901a2072b7ac2c72de962f6355847ab177122436258b9891e19ec36258b78d3a1b02bdac6a70db507ee0fd97b4ab9f052cae758b5809a012c19158b3908a0f72c58c7e7114962be21885870ac54bbe16a872b0aea12fc97758ad8912123c61358938af64ae2c16c72d31254ed69da8760aad360b42c09568b15710cc23e58a988221e72c53c2430d5a0b1c15558a5a5ce23c44108881098a15fc3b086490a89628e35682acb14319c4156589f8aea4d4aa8ac1c92a2a0782900c57b240162762bd84890b5d60b635285810ec109d616a838b3059099e13382750ce51ff62f583c30ff9626e34e86a516190b5e2f882d70f4562660ac813cb12f1a2cbba5895a9824faaa57c4bf295d624e35c9450b12317d4bd84ccf999e0f0c623473f8e7e0d52c47c487239552bea5786410c8e4faac46c1a90505622e33c8738b1130fac1db5887a42e5a1c9f45885ad3e)) (q (ReplayFast.packedGroup 6 0x57be73c87171c7e39a471182fd1a9e136459055ad835639ba6f7c77f077f17e42f983bf046607d468082ff1bde38fc6a78e790f0e1c5c2d28e690812054426c96bb024d37be2fc85f3077e08cc0fa8d0105f666cc71343bf8cb237bccdd99d733b256b4cd887170f0e34043a883bf0576673470785f3033e36b46ef8d8f0bfa6754af78cd4b3b3388ccebcdef33ae1d140cc81ab0f0e1c5c2d299b11c7e39a46c095d31a9d675e6f7837f0f0e66c473759d5846a5d7aaded5bd1a7166ee6f799bb0f0e589c2f98ce1337237bccdd87872b5a17cc670874518b20f0c70759bbb37637bace9ce791c8217f46df4def8be639e47208def1b7d673eae48da0b39b386470784d91a85671ece38de8b38b19ac37f99ce952f0574b3296be8a5b2a5c296877f337f0d0c38d562786fe388aaf3c5f30bf266faadacdb519ee10f46d855b18cc2196436d55aba44a31726feccff1c1e10f470a4a9786862a5a689ccf51b12096c6c24a979a261bfc6fe8a97060e670ca8bc1ab2b5135ce6b88d7304b633ca54bca971c46344ca8b86ff32e20c1c0c88129034e67126fecdfd152e388a6fecd130dfe06741834da99bd636e412d8d0a9a27344c02195170a5a198432c871b0db61e1413899cc9a271c7c6898da78bb25512689c52d152e368438d86d52b552a5e29685f516b20d0c38f871b0a321e14af38d130906369c54b8da919b24d9c47087930b6936a6296871f0e361e1454b8043083a545c6d4837d339936a637f85f30bf207d481e8081010a0cccce881c72b612a5e0ec871f083a14b438d86d50e0a19fc3c286ff1b520c149b388df112e181c01e840b06fa14b435d86ff0be617d42fc81f5207a085419999d11b862a5c31d8cd9110a06fc0de806c9b8737f41ce8de50c2a370a6fecdc50c2a37f26d4c1bb0602670a6d3c52d06861c6c68987850e3e551429683430e36344c36a95e70e3e5c546d495c9073a369c2fe8de29a27579c29683430e361e1438f95170cc2196436d94c702be589cce88d132e2a56d2689c5f30bf2010c1188d1303e956d633086590a5a1b6ca8b86bb0dfe56d411682cb32e2022aadacda92bd20c3497695b4b3a317d42fb850507ed589e1a1871f0cc2196429686db298e057caf3871b0f0a1aec186808301120ff4298841b082e674414981c72c4e56d46d45627a98e1bfc138966d060956d611495eb2b92054c6d2804d2c4e36d46d980e70c2a56d2b13c5fd039238dc71a80e72c4d36966d285fd1b99674633086590a5a1b6c2f985f9058e07d46d499d30bfa38ec71599d11c1d674e6d68daf1b7267460d283992b914d2e9a59366b39f5b6c1b654c78dfe0cc414994c6b38b67149bf55c9ab923612ce6cb8d06861bfc2f985f90606673411882c703e9673637f8305338659ecaa0819b030e4dface5d5ef1b1d4b4e2fc85f725a531ee34d869f18f514b61a1852cb38f34fc26c8de28a5b1c6c5ab8c8b0e3e1e04ce3852ca5a7567496959c78be617d45a6862916a5579e2f98b4c877f17cc2fa83be9bdf17f45a6452d8a5a380c6de99c7339636840b492ed1a6637bc06d80490442198433582af055a0cb40e38d6d010603ec0798149079a39746878e3f2bd2096caf359cb9c0614b46de8221061a054cad583991c620a4c6eb99c9839207f43f8880f067d671ece2967b2b563682ce0c571199166f635f8df09917198433486fd0dfe1be42fa871b0e3e40e43c385350b9a175c2e093890ab611dc64599b11ce9322e1208c8918ba15f464550398e361c7c29787868a5b010ca8b86ff0be617e4cde8305338208c40fa8d0120720564162808b2cda389c3c3852d0e3d40e633586ff0cb217d42fc9038b38b1bfc6af59c18dfe66f4182866b0be619642fc99c103ea0a240cd99c2b3831bfccde83052a820d04021808900e6020411583333382670eb058d8eb3834a242fa85f7030e066c9bf81c7027603441fa8e270dfa17242ed850eb37b2d5c2f985f5337a09c41be8e791be20aec1df42718be617e413899bf846207d2cdec37f33795746ae88e6eb37b1c7c33086690dfa1bfc37c85f50f0e17342eb85350a5e17049c4855b08ee0ac47365039a072531acddc241193166e66dc85fd1c7566de2f985f707a14c866ca8d031af2037c0a69320abef0454afb59b58a0a11dacd9c78733630904ad659af883a12dacd6c65f0cce1b62a21d83928854c0e20e9302b0bf19e494c489fa5ae227cc2f59ab8e165c22cd4d057239616ac8ee59a7a0ae47542d691cab34b441c8c2839b20ad5bf632b96fcb3475eb438155598ef65562cd0d1c71e42113c8da599f9e3611548d8599da39e46ec2278f26b3371324cca598588626612cccd2d715c9665e94a879126a61b9c9cd583b80ea01c429c46af8d5e5f7222fc6ab0cba117c36b57d5882e107423b563bac7615e42bf8cbeac7732a42ba8ca0a58b2b9c962963b2faa60eaccac05300ae145ac1dcb57168215ecc1d8b0cac774b145ab963b33272cac2bc8b40ac774b1457381832c756646b36946aac772d5cb1d8b2b0b062c329d7d3af018d4b165738391258960fe0c1963b8ace5f1a962cae7258a060cc1f502f8b4e40ba962d63b332215bc9628b40b32315dc595563b961a15bcb1d598f89d213b47ec598d87364512a1cc10d28715aa602b96a8a3f7060c8fd47fd8e121ff2c1fd83f0cca) (q (ReplayFast.packedGroup 6 0x3546ec82d11c6e095415996ff2b764bb49904def9c8208d41c1815d0686373402687f3007217d46a28e3f0e2e087471c81510f3203546ec8e370daa67546f792c31c6a1854101838b15c937be20a96650271376637f85f30bf2039c0718d951a06527491f4d85843a38fa66fc4e70bea17dc27584f11c72646c71a480f86520c34b008d608c57013410e879882af01340258dcd06523582064ce410192050c0a981571b2a38e42ed92ec8193203c31580c9043601342f985f919ba579ca4e82551a0600dc3cc878f1b821fc40fe800f016933760268db12bd607249e1462b8c560c3418b94391ac1032610d8e411a8a358418b8d451ac201a403283fd1c7e57a466f840501fa1b542eb8e35096e112c2338d270192542c3da462b8c56365419c8d1f19ba0c5c6b08d471b6207240a795df043601344078d450f1e1fc40ff8e3f0c2a38d46c28dc3882e1c7a6c2c5f50bee0fdcce884e70a1a38e471e85a92d41351671f83fd19be101454cd9d11c6918ae19c8d1f19ba351c6d881c9029e577c10d81f7009a370c08081230f761f043f887eb03fe2a6440792cd0c5638fa68fc6ff04e20c1266ecd47029e086cce48db09517040c9c548c38f8257a4966480f843601940308a8b1b62072466e8de31a3e203c6ca87f1118607f46b0830d0626370c0ad8e2b021a04549768d471af2169409f84e72e3e1f1443b85291c720a642ec8d2701ba38da407c80f1a4e035c06e8d031c6e35146c24dc3861a0c5ca108d609b0b347c6ca80d51c82177436a91e3038d351613b8e0e901f203c030821b053238ac189833e9a3f0e6406c95fd1c552a2e5458de319bb03940708be39b2a2f7e6818bdb8342383a545c2711c1d26ce0a681229363579c12a80b49187086c18b81fc8fdf198433582b30db20aba316c0d901ca347a296d60d1bed0b5e6ab810d1a7d078e3f781e3070614b4330866b0bea0b5c91c82ab2bce0b1c54542d785ae1bfc183862d03c60e0c29686610cd6230c02a86d9055e36cc1b789b091870b5c37f83070c5a078c1c186610cd60aac15980511b66230c4d8c38515d51fbe680837f03c60e0c16b86610cd61bfcc2883032bce0aaa316c52d15a9135e1208bc083c714b40f184d70be62f6c16b871d2e2a39045d783c31781135e29685f503c62f7c2f98bdb0fde18a45f087850efe2f5c4d8852d03c62f8c2f98bdb0cfe1c1439c88e30f2a23843c982d70bea2f7c38f85190c522f843168d452e2a582c16386d92bce135a4d8c52d03c617d45ef85f317b61fbc3148be10efe2f8c3c28bd705ae1c7c28c89b11366198437e86ff0df219642fb936711c2238c3c987951a8a33740dd923904e2370cad486db082e0fd4ce881ab035a066423393869a8b198432c85b52ee60e8a66ec1e30fde0b5c38f971505ae1bfc183852d0be633745ed47ef8a5a078c3f7962717c51fbe0f18e232b5a14b42f98bdb05ae1bfc8f646d98bea17e4116821283c71b640f182d70e3e5c543f74c8b8e0a5f823f7c27105ae1bfc18385f3035639bccdc8b4c83c714b40f18e310fde0e52545c2d71915078e0f187ef86e61b620f1c6d90a5a0b5c6ec87ef03c60cf46a247ef85ae3934af541e3aa2e14b46ec8def05ae1c7cb8a819d0be63ff4ce78d891b0a3654545840b0fde078c15d82b929491fbe3f787e7110a1e6415f863c9bdf06ec6f7951785ae14b437f8dd9060d3936b8a871e9bdf0b5ca8b4dd98cd619842fa92391c8536ce02085f90bee029c08780329a8b0e546fc4ce984761cfa36cc52d05ae1bfc6fb85f50db1325e1ca82b28db30c0c18292392872357418b8dc88c77365c6c386151b410efe6ec8e7885af66dc16b82fb05ae0bf436c87170a5a17cc31d8cd9267e57bc1df86bb1926337c31e88a50fce325a66fc40b082238e264bca992b56586c6e984d91a792a666d8961b1b9918ee36c95ef0a5a33646d282d705fa2a6447e8615080a0efc35d85f50a5a33646d2933f192e1c5c31d95ed114636c43f881c903fd33760d599b899b317d42fc82ea95330efc16b86d90e2e577caf786bb0bea013410e8a99192e57b41208d471c7233642088151337218ec44281a500da06fcae44a99877e1b643c286d90dfa14b41df82d70e2e57bc6f7862b043a0ce433086690cb22a6429d9841337206640d295c919be105436d8373056a33a460d8bd719ba0e149a54ce9abf2577c6a2992f2bad337e2fa85f707ee16441fa4a998ada66e2544c3f51c6923f671a85fd1b651b6616b8659077e198436c82710dae03f411a93130be61c640b599d315110b5e47e87192bde2a6417f82d71c99135e7078dad1b92102c2fe961b316218f216bc3bf0efe23f4af786bb0a5a17cc2fa8e0f081633a46d68e19044617f426a84d719be2f6c671863d0e761c4c45288d70fce0b5c0f04a9991fa57bc54c99cd1c9957b62fe95ab9b6e136469d4e4d8be6324caf68e0e95330efc2f985f9046607d41638a989867340c68484d919dd2a663308659077e1b6c2fc85f3046607d4335828901ee02c447e877f1c9a0d2c0218a992b5630cc64855ab91fa6732619cc9b146230cc33f93670116237c251884b2b5539362f999cd19252a661df87850e3223f638b816b2bde0efc29686610cb217d42fc85f70dae1b643a59313046a03f410996652cc623f401996a9153237666ec86151c99) (ReplayFast.packedGroup 6 0xb5c14a80c50be617d46ea8dbb1c9239d42fe8615168d18b631681309b930ea41ed47cf85ae027c028803f25121bf437f812d023e0a643e7810105ae0a54028806101aa571c09784e70582372418d83171c5a37e4b16823502c64c0c7174dc98202372c6e783152c5a37146e982352d551f3e16b8299034e014414a85f90be6527403187cf0fee37c46e485f90be6527401f806301aa0c6c18b8daf1bf2072411a816303fe022c71884150c2a38b26f8c7f71b925ab46d64d61825a018403280c5089611a42338d611c8e04c41d4862d8f9a21041ed42d781ca039c37e86ff0c5a38ec6f38051013e00fc94482d7025a37ac0cb81a9023d0b5e99082d71bd637c42e88b1685af355c69386ff0dfa56ecb9d8051007e027c94482d7024203141dc99c71bd6172c91f53219aae56ec69386ff0dfa5cec2d28deb247f52e4680856ca47b51fcb3f51ed88024b327fec405259939b62f985f92bb6527499f4e699cd2088c6db4e41ad721e6271fce371b86571271ec1052c89321e35d82d0990b17cc2fa8c851906320431487190f0a321a461c053118538ee07280df19f538e60aa81471acd38de027804d1b9d38d6be8960e9c57039cb044d9186360a646c84e0f8b865ffa6fdc37d03e937de225857b303d37be0a298ec9bc713c4a674dcd82b6071a6e1c32919b136ce25e84e2818b66dc0624db18ece167a6cac7b12d4d35e673c99bd1cc135ae90a88be9ac717247304d619cda391c2788d6898bf317c98f4d479ad6351c27484eb1ac5351e72284f11acd35160ad946e9a4f014c08a83f49a07534c05a4cddab1205d25f1c41733a12f7e09887d117b721dc2944a9981be393a4d9c05300ae144a4d8c6d52a21230e0869288901f0434b1440c5818a38ea3d9c0511b650b062fa85f7330503160628d470356383a064cdc12be1031606480c51bf6048411282211bc6347c6d840c9819203146fd814f058235840818123101e012c0628dfb029e00e446143f58bf217dc01f9894858303146fd814f05821f0409086ff060a048c0828d451af10b06064880f019238dc16080c51bf6053c01c92cd009e38d46e18039019238dc16080c51bf6053c96680491a4e013c71a8009000a1fac3d5885b024217d42fb83f533a2112c2398e391c7a169c24e8e3b0f665c6405a8db11a06347c0d181ad33851ece0248d27009a373415d82951bc50b061fe840d08022a6471c40c9818a37ec0a781210dfe03246bc8105060e048c68f87bb1bc61ec4160984f1a4d0b0606281210dfe0c1c68f8de3060a37ec2f985f901e20e746ca8e410bba071c1be808503e9055e06c960e8193032466e8d94819303146fd8399073a38ac6f1829301923732062ce0f1a8a26c46bc81571a0603143d98dc12be609545f18de3046a03f416886d51c81055e6bc81050f661ef45ed89b31b29031601c81571b9a013440780c51bc608645ef8d95029a38dc6fb95e90f3a1ed4160825517c6383c6818195297235e4b078d2697bf03146f187b3101e37045ef8be32be235e466ec18d1c752f8e2f985f904aa096ca5e8db0818b03144d8cbe31b29031666e8d27018a340c04787b302ae3734407804d2bd238dc6e08039029a26c46d896b3042e1e743ef87b5018e12140e040c599ba349c0ab8dcd101e0134af480390be617e4a4e8db1042e383c0ca8d79012e06846ca814d0189361608289b299bb33747078cdf84ee52e266ec03902ae37344078cdf1b62085caf4804d17c636540a68e0f19ba09549908d45833238ea66ecdb1042e03bc11a829905a238ac66e96730712078a66fc051046a1ecc6e085f30bf2010c0fa949d04aa340ca7595f1028a35e4afb8d6097c7383c0d28e3a901f38dc07180e717c5055eaf48e3702ae03a406e8de3052a349a0abc80f19b20ca46b0814502ae0c3401c92cd0f9a5802407c5f30bf2203c3e687b719be378c14a8d272d12340ca4e8db1044638fa66fc21f1b620bec70747b38f921ecc407c80f19b11ece3e481210072373402687b31ac205146c28d450f32337c71b80e31ffa340a66fc7b31ac2040c66f87c9083a10546f78e389ffb1bfc2f985f901d2039c6f18d95293a48f266fc7b31ac21f2408186ff0df217d466f8e392b864e246f7d62d1c69337e3d98d610f9205ac45f84e719be38f46ecc5bf0a7135166b085f50bee0ff471f84051c6a0fdc544c4e7117d1ece6f78e2b1a8a378c3d98d031c9a57f23d9c7b31bde38ac6a28de315120ff46e6804d0fe600e42f985f9293a36c40e4821703fe38fc30a8e35082e105471c8e3702a237643cc4e4d8f662a5e06b968895132a2411a8a96951317d42fb808301de03f407a8d271c6e340cb3c844b089e2a226a2c15d0686373402680390cc219ac2fa85f7056a0864156813f0272009c7268d450106033c07680f107ea365471b8e35029a572a6a2c34302ba19ac33082b5055a04fc09c80271c9a373410c804d00723ff46ca814d1a8a1e627fec15d068619ac33082b5055a04e401380d3027e39346e68219009a00e40e3858b1ffa38e496e815108ce1e642068e369ffb162c33086690bb266d2726c0d501d203940698e371b2a11a423381c70bb24b726f7c3830cc219ac6f782aa9bef1afc71f4def870605746e6804d0072198433582351bde078c3b687711a8a38fc38b821d0ef25cac71c81510f32))))) (q (q (q (ReplayFast.packedGroup 6 0x1154228918a80b30164000806100c606b46c7406380023672030c0590346068470e40598002018406283b90cd619641a780e1026a05842e382c100b237946c48d571bd213b46f5819f034a34fcce38289020654140598b7480b301641a780d7000203542f48063061a1b6491d8d531a3236446c340638bd201641a780d700020354031829524763462031c5e902c204d42e382c100b20004030806500c6035406285ff2476366c6c3863b1b2e0ea427683df2d22210c00996248bff17a402c800101aa48ec6a945e9826a1c7a2e3c6fd0bd2144a0b0c059069e0384071800101aa1bfc6cc8de72476071c0b087ce826b04d41a780e3000236640b480590c5904d606a80592ffe107402c834f01c2035c00080d51a32362409a8469096e1b546d14135826a000414a863b1b42365c0288d53083a035406283b90dfa17cc2fa8d9f0a2e13c46568a3d2b924c041188d1f02ca4c0a02cc34f000201642e385d90b9636722e3c0e3000236642ed8e6080b30d3c07180010dfa171c28985110b1601646b18d988b8f0d3c00085c70bfe1fac3ab8d530ba635a23f5cd9b0ba639923abc5a501c2035c000806100ca03142f985f50eae34646c48d97052a0ea4276863b07be30dc656883b078621b429247578bba174c73845ff8b8e16941a780d701c6000433086691b3235946958e531cae16f472d847700ca03543f593a71af5171e2d2834f01ae038c03280c50bea17dc16083fb1aca34ac7298e5d08e6396c27587eb1af61ecc6a484d919090d3e0008cf50b8e34141a785ff1a0e03743ab8cec8bff17642ff4757869e1d5c2d2800119ea01943fd85db1a211fee06283b91a1a33c437e8d090a2213ac68787eb19e61ecc6198c848fd713ac06285f3020e573c59383c315e11d5e00087fb19e917fe16085e9882a570a1a7c00119ea0d3c2e38d050bea17dc2f48d0d0bfe0b043ab83fa8bff03141dc85c71a0a17a468695b3186633bc2ff8cf08eaf11cc68380dd19d917fe273810300c2536a2f4c5c71a0a33c40008cf500ca035437e856f0bd25ffc28845e999de040c06283b90dfe1be42fa9389082e30cc68484eb29bd171e67880c50dfa0f541d485ff19de040c2e3856f09e2145c3ab87eb118633b422a85e8918713c406283a901aa4e9c22585e88fd713c42b780c507521bf437f973b0bd22c942b98b228eaf13c46778103018a0ea40008cf5077217a42268d070bb230cca6e45c78bfe000467a8d0d0b8e341c0748cfb0fd61d5c3fdc5bd1a151fae37f81670f9f347c1834757800218b467a45c79a1a000467a85c719da17fc032846919e233bc08180c50772596c6198d0909da537a2e3cd0d000233d406a80dd1a0e171c0e3816702d21c7a316c0d5038d17fe0008cf5069f067c68542d7ad1e22fa000c00101be33fc00080df05ae0364676829519f2579468781351a0a1854062827119ee17f42f985f5168d0006073800105ae38ac66f8e1482c713ac09840018bf20b5c2f9949d01b203140008d331a3617f41a781630bfe18b46e1871e8c5b34b469486fd0be618b468b45ff81b200040b1834f1a52031416b8d330bf217cca4e8d1b0bfa01940318d1d0c2a1c7c31c8719114a1b543f399d504aa077a0b1c0d900020d3c69480c505ae34cc2fc85f3293a346c2fe803f01aa17d420e81631a2e17fc68e861514f64c04a638d21062e2f620b1c41d02c6031406c8001069e34a41d482d71a6617e42f9949d1a3617f401f806501aa17d4029815f011608b468e861518ea11fcad284b32c961df44218d3103c6160c1ef447f80ca018c455863882c70364000834f05ae17e42f9949d1a3600fc33086690902058cb25803f000217e416b85f3293a036468d834f02c6014c2258d291a66035437f87570f9e34741168dc3011634840ac847f1a291f3e06285fd2c8220f43f3961a8eaf000416b80d909461c7c4538d2482c7112c06c8d29018a34cc2fe86fd0be6345c0b1841d1a5a18b628984ed164d058e06c8d17018a0ea416b8d330bfa019406a85f30bea18b469695c309da0f6c6568a3b107a18544198d1d07921b6411684d9298e022c0b18d148c5b036468b80c50bfa0b5c03180d50be617d42ff8d1d2c8218544218a7b0fee4c04a6a8d208bff015436c9301298d17a603080650c590d3e16b80d900021bf4160841500b2118c697834f0a22172cad386d51a690d3e06c82d70002031469985f90be6527468d85fd082a01642318d2f1a62674469685a91a5a03141a784d9035234521a7c5f3191a080e2e88718826b119c02c40018002065c0288d27007e027c9448101026a35846b4413585ae027c96a4001813e0b5c00092d480b317d42fb96d280031f3c028803f013e4a2408082d7052a17e42f9949d00b201840328063018a00f433085e9089611a42338dbb026a392c6b68dd71b0236f467583a911860a640e48d4f0ee238c40f187550eae048c3dd87c110761f4c3c487eb07b6027404d80012c3613bc2bf86550bfe044c1a787fa826b17e416b85f3293a027c028803f25121f3c225846908ce36ec37f86fd2e760a5403180c50772198433585f51b960a643b8836f03c604d46d285fd11fa59046d7861510862b943fb838b040504d6233846900a200fc04f92890dfa17cc599857f164e143c09a9303058652e26e5c6fd0dfe047c0d48d689b77) (ReplayFast.packedGroup 6 0x1e403e98832e7e1a7435286a1116e34b451e803f141a29fc53c877f26e24ce429c871880374d0c00c832105be262c05983210dee02cc19082d305be0f0400d934300ee011403d861105a222bc15d8d31123a33a400e90cd0bfa435a48ec3c10032010402182b90672337a457c61126860064457988313511bde16982df07824d0c48b80190d3a1a9435088af32fe1bdc4cc89a913264dc44d248af85be18444e546f780321c3c352869d05a60b7c1e08917268e65fc37b92e7097e23c4446856f123a18444578a40923b0064350869d151e24063bf9974915f1c049a18611142661ec52c46118efe1a34681871a8783006c9a18917003226b44e78b9d310665fc34e86a50d42291454e8a1726e22a4a190c0b30036245c00c9839003a1c3c1c4935f06fe273c11d94c331060b5491986a132fe12fc5498a453122297215cc389057647ccba5401da6860dfc4d6401b80364d0c480401b80364ecc46b91f10d0e006438783892fc25bdc3ae981b254e15bc96286a5003a0ae416f8ae526e226da15cc4c930725ec43349840803b006438783893036191cbf096f700364ecc46b91f10eba4b1434392a70782237440682b900320e24387875d003a07dc9b2898715c90ae648b80190e4e0b4c16f88c7097a26f200ec01907121c3c48b997106720c844c389c5137a26d4275941280370ae434393430032006c00e899b0e1e0e24bf096f730364a9c4e08a590d4a294c39982df140a17d4381937109a50ae69d983c111ae4af43439343122e0064c1498310572268c51c8a0d07125bdc9538a7f26e229e21e0c043008a4e3c30842b9922e4ecc46b92bd003260c4c1488df112a212c9a182b91332264c1e089a92ad64b944d243c1a686245c95e80193062264cc1489990bd61a1c3939371131e26941e1997d084a1a8412c88ae8573245c00c9829097e4ecc471879511ae4af446e880d10c21a1c01a870f07124faca5798fd254e1924169854332e20ce41cf83a105720adc1b384e309be0f040aa95a300965a82059d343122e00644a7838912b225fc38396f7123a25ec4a9949b0d5a25ac4bb80b33052187c4ad83f112c9254e00c9343129e25644bf89170e0e09d44c3895292b300649a1894f0e1e245c393873531a633c44ba89530bd61c2416a896f1a6a25ec33b974b11da23ac474884b118e5d4c25e896b12ca48344ac895b07865f0a4b7ccf112a64d0c4a78d57122e634c4ba870900324bbc2b5896e9aaf15a44b54d49a3e61d7a69fc69d0d8534d69a2897f16eb1a345ba4d33849a0e34a944d3184aa245c00c875300ee0104021804500f61aec15d82d120ca417c82e8f4509b2418c8308a658e8a17343c349e98aea65ccc4f403f8cea1a344f48255003201dc01f804500f60b4453f869d05761b142478a650f0243a421e8ea88c23184439a82550086011430786969a5f1a7494644478e12111a696c04515064e3c54e491d8086011448e938f0c221a4c4bd4d25809637ba690c69d251a3476940974a9a3715bccab4d1787125bda679c69d0cf24fe248ec91d12e9337e1bf830a92830a4c1994939884a4f4a496c04b2759249675c85fd1d79234ea3e82e52576084446949218dda22ca48ed34514fd244691393a4921719d433f86792fea29fa482c6790e791cfe21e96b28bd316dc2e6876a803333cc48b80190bd21cfc94f89048e7f1de439f92bf12091cfe35b8cdf0ece241403b807b049a47ec86045e98d6e006449087790ee6249448e89410bd215bc2c98595122117a64a087710706345c3838079003604e43bc80770082010c02294b70e2e58fc30789011272242c49682d52fc219e4247997d07864f8439f8f69224208f42f44d15833248124a0c7731281247603c807700f601f4bc786010aba16544a08911a8b623843c9891d243224442448938924b1adcaac892492430d3403c80770d6e0064aac81c711924e8cc07876d269a0e0c1bf892096c31c1cc0649219a2e250200cc019253e4e8c2b788c91a2a1c1c39d88d7257a48ac49084bf0a7a194c5b089049a2b006494f93a300f201dc68a85a5038e4d3468d837f14b9346e2b789411a36634c49693331215346e022893912824e3c49695631215345600c8d15124a1adc3b68383253e2324ba189051a2f24049e2891c9a2b2494c6d894096c34b7c48040198ef224e43b9807900ee1dec0e3801b003234542b792bf030a2d8268ac921128201e403b81c70cf2616c0b68b618ada2d82686c7070cf25602682c51b10f133be33c8cee9a070bbc3a54cfb849a232a679c07900ee01ec03e966a99e30dd49ae44f5af9a13d2677c577328133b61ec926c99d72714c6989ce99d3268cc6989ac99bf01dc00c8c8d8b2a034a642c37126b930de210982c98671a1c6744bd9811e035c681968896eb1dfc3a44a3d8086011430748fd85ba5ec2461c679254d1806300934301151fee1c392a28fd70e0412186952be918062b7978f0c0259aa3e1c05500a61c0419b46d980aa014433886650565180630086d90eaf247c2c189128db3015c029856f0a2e1324316c9130b02248a300c05700a2014c2b7922d0862180449185752df624a2300c91f0afe248a2ffc0f1082a119c25945e9ae320d3e3e1971e82c306c40d98281018104d696b927332a102ce2c0996880c71a04300406180c2465c227918c80c3)) (q (ReplayFast.packedGroup 6 0x41f4b838ec6a5a712b416786dea5a31814449956a8c0b19dc30252a98e1254f227cc3892545110e01b803d084619ec243844286a36284b7c431990d212f41a8831909f113be01b803d28f1138627484ef09c1181601d803d0c5218127b5c77311913b0e01b803d00723b0c0d38f6aa52712fcbe552898cfe4d9c997924ea4d300dc01e978a863f212c18f52618e0e12fcbe58863109600dc01e868528f1493e01d803d0e0a181a91fc3172f9925960ae8964803300649815233803257da913c0192db5488600c92d2a3e70064bb64949803225228f6c0192d5147ae00c99a2a3d30064a0c518f80326482872c0192e49437e00c91ea84a7006412950cd80325eb2860c01930f1419600c97c4a0c70064bef506180325fc282fc01928d140ee00c97bc9f8f0064bb54f6980324dea7a2c0192e653cfe00c97389e2300649494f0f80325cba786c019262d3af600c93109d770064b6e4eb980325bb2753c01926013a6e00c959c9ceb0064a9f4e5b80324b42724c019287d391e00c94a09c8300649c14e3b80324e1271ac019270d38c600c937e9c5f00649b5434580320d12716c019264d271e00c89c68e47006439148d580322352715c01923d137e600c92a89bef006494448d1803223426f8c019249d00ce00c8032811700640454023830e008a6f7cea721ea10f48724365a4720ab2011c18b004603cc07c80fb01da51ac3568def072a5c3c1b29221055a40f4bda92389bdf008c07c80fb0ef21b7a011c0230ef25b7c38d87190b8648ea011c019031651ac35683952442508c119818924765c3c3c287190bb24c9c36b80230d1607d26f4ceb704b641d26f3c019338a5032325c6fd0df661fa322c6450c96654c39c4de5839e09cca4e97030d165c1a6eac019083a4ba23c6c0390f19373e38496e08c831c943204a83809e2a0a3f5c40d0fd5372eaf680c49b930b7ca214dbd8076498224cc681093136ee2d2931c9b5f1c24cb442598c8a09626d2c02d32dd367e3a999669b23139cc8348bd8e1a22f26c3c7072b013596383993a92eb121c4ba4d638e6650526b0c67f32f5355e3a98df69a6b085ccac4d318e12651a696c6b93295340e340955a99e31a04bbd43c1828a0f02675c3ff1b91254e219895291a70e344694ce9842e5ab266fc593296d3216265988897e71654cc242e985d25f925cfc59333352e76202951c953b19f4ab34a9b86fa5e0a35ec7290d792a4ebe790de951f0e24b9f43c58f0a5c82056c66901590f060818122802310f41e287a9016e001400883c09507039c8f646cd81ee5e24b1582d101461b3253fc43d132525360a2810309e226b4aea47eb8b4e1faa197d02d0732445a08cc337065e0464ba4462d80a2015c3168479129a167402b805114b310c4b7c494d929a014402b862d14ba11e42b7844b241a24a4487892314b22514b3b8a7e94b3139c038806f0042007c02880530e6a1d4452c81c7091e3f2c78b90472afe3fcc1bd818494ff49fc96b8759126a1a64bee4a79a71e2a8252ec6570cba11ea316c62d129929664a28a5396ea24f2316c62d1252009403a8913125e243c1e7848512360f0c8ca4a139d36411c21e903a8c5b24a42f9862d00aa014c48789130af6662c2428a131f9642b42d088fd12060c5c8938717148b015c02984c90a2529063489874942f13b478e462d8b3e18b450b4a3d9f8e113c7e64a3980e201bc0e3462d8c5a284c4894a178b3e29dc5318a1b0ae6284e02b80513341283655b8aab07b22aba502d93524e66412305c0190d5a5d04305903c88eb11d4238867293eb025c06c87bb0f7a1ec43e987dd295205d42b981c0939f140ca1549cb81da48ea4e2c15d2c4253a4c6049c1889637dcc0f8573167526f616882552a0526de2788e4e936b00dc72049b181b238d24d6c7b710825c024d4c1032c59269601b80d70f1d268ec35859c92f32a6c34a89788a47013c291851b3109266e2c18b22933310744d8499381be59fa4c7c407081e463a4c5c039006e3a0a4bfc34305ca54eca7f92c32cda2e7a4bdc771054648b24bbc69f10a6121c9f7497588461a7c22b496f968a2b2c1c58ae092d70574c604965864e63024adc03b29090b8e171830892b3052c0984953849e0344057494f891e121c5f944e586ea488226ec4e50dce137248ec6430e79242e00c890a922f0064975490ba6021c6a457c68b0c191fae0a884eb0a524ca445f46f78032014c9964633a2f23aec21e916e8c231c1c9cc9760878300f421e840727a10c8632b866705150c7e46f873c8167195c3b6407d8332441a03dc77b267901e6c6892692fdd01860308f0f1e22113478640778f024eaa022d32b0381010e3ad87fe80830dec01fc68d0efe1d2a01ac6a70c3d007679f8f730b5a3de200dc8ed112a62da00cc9170032010401a8043008a4d0c00d8255268a5074642801d131600fc4d68a9d1506273c387974b0d3a19dc16a88ed11d623c444b8895101a1e541be9791061627d415a8339289a4a2c36283a5063a0c7c3198493028e498201fc01b190a4d149a1891700321c1c485803f13965ca44d4403f803600649a18c8513160114a0e8917326a235c8f8974b13460df402080432f220c2c15a8339269500763f5801b81664d0c48b801900361c243838ce9003a33ac67882df1a5a65c419c82b8803b00649a18ce90712) (q (ReplayFast.packedGroup 6 0xea422780b907ba21143d752698206571a92fd52f2b09493e276810329bd487e0b48538a42b146cc82857924512e4e35c8b929fff07541094b7f8ea62dec5bf4b71890a2dc25bfcfff17012dee5bf85750af22dea5bfcb830ae22dfa5e3c70f0e161c345e34b6f891e2dba8ffc5ad1eed3e5e077808a9d1336ec7cb8b449d0747fc74480e71d0547fe07180df1e710cd602980550669311e3148c46a38b452cc04915aa0f7564cc2283d2a0f31dac2b78930a0ef1c2490f977ea0cf48a4ca14bcb8b4a2f2a7ffc57f16f9129e25384a101153f8e32e865700a2015c2404f97b0ba2cc23f2c7e5239d3b0e384860296df121c5b74e9f8bfa2ad25f6c4eb13412f964a78bed182d253e4a78be909122f92716cfe71fea1afc7fd4de784b63aca6ddcdbb167615c45974dbb8af215d45914d039e362a5c7674c798b5616a48e24c618cbe195c982431d8e1e0c7262fc57b32852fd65f08b11168a15dc5974be1ab4215ec2bc8b0297bf41ec7ff906720ee41e474f8f971fc6102c114959a97bb172cc704bb598c22ed25e5cd570aea2c125dacc5f1b76330a5cdc5fd081652925c8c2df06ea5b2a543c6430dce14f253ec21129fd2986a7f903d268107d617081f494af13249214a4d83161d32519c435129128ae2d988d90e79282eb6499769403520466449f197c22ebc2478bd693cf12fc21283c32902557446988990b4e213421f48d387864e84a40443b8d3a08ec15d83872c6a2274a6288b708750e361c4870f05aa2a3ca6088d70e79029e359824d071a0844a3e88d32eb6029c15949db810e50924eac67b091e631a4e4c68924f11e3634295532749002e12d95f280131a3435487750dad001e0058009000e00143c694e6938700dc07092cc937f03b4b0c49bb8cf6225421d86549343052c5ef498381c659fa4bcc7732c65191e324864730e525ceb40843d2a2525a6083817492c717cc38148658ec215d49f64755a8fa1c2c3aa8183166a2c6c4328b5106f6258a432c70b02da1b8c376886515f1258e03b8b3f15f2257e3b0857530651d56386870b05ca0e0c971875516520deca2147558eaa1c2ca3e96c512be0ddc55b495f8e162d4437193b311ae4af40b68183166a513c58d49578aea1d843ae875f110251b2498d4612771245e16e8302922b00e40a680e50f1d23ee0b2968282c7041c0b148cb81ae5f4454b482184620c0a3b0c57511de1d742ba88ef0ebe15d4477994311f620843878ad10aea23bc3b0994311f620845a786a50e1a232a47dc8ef11c215d48ff48db882a119cb71482191de15d43af88fb104223bc2ba86a50eba223438688da91f723ec410857511de1d844468bdc91f715d447792b911f620842ba88ef0ec24cd463c48fb91f60c3441088ef0aea2454a3a8bca922b23ec410857511de0d1c3ae48fb904215d4477876126e22d42410c82116e923e69aa95612fba1c6447bc41d122d20862d2853b104215b246dcbcb26e24cd45da482191b6208401f48db91de15d4ca18761169e4ae43ae888d0e1a2b44465cb2b25762c32410c8f9089615d44778761104252b43ae888d0e1a236c225857532861d845a788f7119523e62ba88ef3286208447c88f7295a517247cc57511de1d8441094ad25721d74446870d11b723dc46d8ae491ef169429d837b0ad9236e99a8b9091972fd45cd92bb18111d863508760913b08ec34e82bb30965d5a44dd5932c625fec2874865884a560c9cd48078ade5e3c403484fa42a59e2404d64f0181201e2ba857116a6201c95d8b2e900f15cc2ba8b1090070dc4b98824705be512c34981f32f0d13be34586da89bb1ca4c7544438476098a0f7c44303de137218fc52f320107be40181ef063e279c33f8705249e2264432929313a907be18f89d513e223dc2778785115e1c644ab92d303de38b2401c31f1005097601b803b05760972401c9d50e0e4a4c9f3988a8d0710642594617b192177a2b2c38724f623a490387910e761ba446d44dd922a110c383803d00721a0ca2d88dd10c21374be58db30a3212ec30b970d04821594519974314c115962b3933b09c2497cbd789db0aca2802341c70728b6237443097cb097660f447c83731bcd185e4df89bb0ace14bcbd7968709c118162c493a28acb1a1493492850e7113be383929327ce520a270c03d1d86451a18fc685063e13ba221c931088624fa021c3870086098a221c4430c0a00dc01d803d00721a0c32e86950d1a1a444bc895712e61c2468194810c5225a444888990aca632c94e91f1113a21944c1896325ae138430b46838f024f5a302c4430f02257c34a93d6888741f434189d5322228ac01b803b0576097440187ff100e20e44268605088647c434d8a0b00f62a1cba59635134260044e14683a0fa1a0c40489f105761e0401b803b007a09744018839255263644f34809806e00ec01e8689113651e4427880900ee097413182bb04760dd44e4489b806e00ec53e88cb2902226c404825d0576295c47d90df1391232e3c0856b0e92197c9e78a4d1196270a53ec6890f0200dc01d823b04c6200c3ff8839245652049a398d90f0251644d04a23871255a2341c683144641f45154a238f024b44c6c8a228d07146401d803d007229f438486830c0e226443284dc94fb6444bfd8a7d20fb15ac5ba4a7d8f0200f453e82bb21d23b1e01b803b007a) (ReplayFast.packedGroup 6 0x412cb4c53ed88365dc27c5c04f00963e2a751c03d006e3a8a9f3c41b27f943be200840f21dd4f86b9b8f9aa67b057c99e53578b2a4d7a76ec39d1dba4d5c89353d1a1ea0e748934b8b97162a4c1cd911ca6bf15b4801d0031a3d4d5e2d5898ea5a70a8cb5a4eab9d4a4d7c1ce8eaaa52748c4bff4d1385260a64bcd8d12a1d709e49ab500faffe06c2765cecb17b23c5a1d8d3d90761400e5499003224d347e807904684cf0c2c68f826686c70d8c37f86612e760d843b843638e5e1c0c1af83632ed21dc27a9cf4b073a3d4a867c6b52a66647a80fd5b325253d3686790229deb3e248114ea5a03e43dc7a68ef51d4a43ac9698fa0a63b2b3c3148acca35f08b47ff518b8cb219ac145511f9f12411a88cc26b04f619ca88ad8ad18de62b42438c44a21f4f4488a50e38cb219ac1444f37a63a408a796d0090d7e408a747c65d285d365e32b9868929f3cb479b427f929e0e1413f400b80163e3268cc41707f118ee0af8e8e8173031431d8d191b32365c05c8cf498f71a7463d50dbacca598c0c250a18d6e0ab2834c38f291109fe9cc8aca84db09fc13650199f124062825c40b080a462a7a4c14d1e913e267c4910e9e93054c7a45003a0062e2a7aac14d02a63d52800d0192002436a801c6bf20d140061ce839b223120be4178cea84af095c5ec4fa7836209dc0d94e3d829a38f269ad0032096400482086151a693a1e01c803d006e3a1a73fce7f1f4d424e8d783ff23313e261cc913a9dbf013c76f4f379f123cac0a48f36a1074e6457a4fc1809e012c7e0506987360e7488f4ec18b260612751cec11d453ee608d99149cff039473f4fa79cfe03a40708e989d0b00e401d80371d093e6e015978c9a2711e420b90e28637673c6898ab4862b41a4110822921050c4e18991191f720c5c8504313862a3e9c1898f9a862b0c5418d9092a0ab051c0a98fa6891b12542468af4823f047c6fb4f9385762aca7c3cf870d7e3e4a807d00f0d7e4152803c6bf2f4e401a867d0cf221d4f5e0ea8032a1c71ad423e8479085e0fda4c7c0e703821f7c3f0879d1506263a782c0e71e093d067a08f389e5b0534796435f8e5e0d7c3814ec585762f62760cec50d7e3b0280fd01f21c5439e06a84b91cfd407e203840f21cd3d6657b848f16793d0679a86bf1e813d267a486bf1eb1401e80386bf203d433e1ce90cea7a35e9c86b4c47988e3112834d069044644c276dc04b1db54f0e02a822d011537360768dcca77f0414b2150fd891e12244e94c798b5616b487e40ab815606123f2cc790fc93b6e0248edaa75b1ad4bc953ab80725782093d399024d4e869cc8b42a6ff039c9bf4f89829e05340a28f88a117422c7a64f9780a23e5a9cdcfe71d5229fc87450f9acc60302871d0f90816438a91fc6b72f250ec61d897fc8543493415050bf862e0cfa845d0bf1f4248fc8454eeb9dd6474420291b09dd7103c20091bc8917125c249848b184939fe73f80df01ce3a9273fce9501c6402a73ece7f1cfa3baa9ccc48f09122bb273ec0e301ba39f2775ce9901ae3baa73fc0df01ce036473f50dba17e0e6486d538b81b2393a9c3c49309162bb29c2c8150f693cb60a981471e594e0e88185ab21e94dfe06c8f1aa6f7070c0e2808aa6d71accbee512ba2560e748264f8f829a3e3a054c24f01520ab29afcfa7073a3e327ccc69710113e167ff923906113a3e397967480173a3c7cc800b1f094d760039284a6ab05749aa534b80aa4d2a9aac32902794d3612d8ab49dbf012476f525d84b63a7a099c1030265049e0a6925d024d4d2e75c8033039e0c227c7c151028a3e3a798c14702aa3cc29a2c5f90cb21bfcb8183069ffb013c7fe534381e24c4299ec115027947be15d91ee815702ac15641418a1a050299dc8150f512a2602580390f1e1f1c5448538a6731aec3c3532d82d25a0a32dc72f0cc6196c39686db0f0d44d6203969292e7101c1d48972a253105c29c5121865604e2863d439065659b284ac0e30f1e1e743d887a92cf2121405b508f85f21c0a139c2732f11421e8479087044e086484a5087a11e421c10e90c6a11f086c1148225211d425e84b82192191192eac6864aa18b19cc2ab97929f3f142432548158452205277ec4ed2c5a202c1f04edda18a44a435f913490cb12fc432432b89fe0caa4a6c4551299005676e844f1f3d003699284d9001a00544b94eab9d563bf4894912322424cb47aa532f9d562f6477e532d87fe4b4e22a92d2949b29342b5932ca427472c9098ed4a65b1dcc52687490cae1dac2e18718a42710f48d14a4d8ee6239c909932102ce29343b9872d038e068c0d280ed0e96195c32c865d0cbe1dac057871900de48c492984fb0a024cae1db8eb8a4271dcc9095329b33a11442268f14a427069491b9212949b1dcc0c68a4ca64f3a042278ec88023101c00853218ee61c6a6f4cde921b14c761ce910e8f2f08ec9a387971539191e323982ea62f50f43b65311883212e2782c0d91e094c0e26293bf31e54c0611d868733020d52977c67b109662fc21f518f8ef2463a975c5f52a994ba612185f30d2619ca40cc23b10314b8e2bc875c8033014400c52d381ae2532968c5a1053a0a643b652a9880259ba94ec2290072053ca8052938cd2198423d47b9889e5a9c3dc83dca50b00e4af1527981ee39ee20c84b08f5f055473d40b987fe)))) (q (q (ReplayFast.packedGroup 6 0x10cc0888eb92969094612885d70d76107431d84b884a334ac2358d1301461ad405286bb0ee618ec6f185cd07625ffc38b91e30ee24afc0cc8d35054609447a68f53221e1afc84497cd1f39378e6958d1301461ad43b892bf27c234d4151979b323611dc21880ac9a6b563c056847c9a571aec31d963f0ef61dcc68980a30d6a1dc469583b1010e1ad435d856d2b1e10c4c9c90cf07664b4a695c0a30d6a344c052863b2ffe06c4a5c98ab01811876397922702f641a412682ab04263ffc30e4d138146163c35d863b141a2f7e20e84b8941b028c2c7863b2ffe029435d950d05a21dcc38b876726ad18ee3bd923087f310742eb85388763173429c97d5086215b2051c77b014502ae1d880aa86270aec55640a3aa1a48c405187170d7666bc05282d107f2061c0c8831289173b749c143f9aa1a48c405187170d7666bc05282d107f2066c0d3831287f35434c1d92310146059438b86bb335e02941688bdf0e5e0fe40e380d3005600a4013848b036a3cfc17b84d32ba21c0a1fcd50d307648c4051816501164f648f687170d7666bc05282d1038e099c18981ab21ea0aec1fc8a0d208102ae05582ad04963cfa055c2ad015619ac08d40a3814a48c435d950d05a266bc38b80a31a26253cbff876530762f7c9d3863b0e5e06e41b093e12ce25a549a2861f02365e3c1d880ab055a092c74d494f8142030231dc19906250fe615d839d265d028e05292310d7654341688717335e4a4c18980a517be1c5c3b980a31a264a4c2b6853b24621aeca8682d1335e60ec0d68f112e761bf4267863b2d2a59c4bfe826707f2034c151808d129e422c695839d057628348914d2b9fbe41248208de31f190fe67e0894f1d4a3aac15e82bb07f1028e05292310d7654341688773335e60ec5ef872f1a261d9469594b9018200ac014802701465a54b388f3f2ffa134cae88f990c1e0bd4aa78f85214134ae918900e9a272f7caa54d07a442155c9954bdf8b8248c4bff80a50d7654341688717335e1d9c80085c104cd24962a5856c8fd3060c2cd461d8e0600c4269448b83560c4a07fd7fd2f36082415180ff23d90ec691c8fff060d0be60258fc484ff0e5c80441f583ea0c12128cf2d205507d60fa830a823f1bfc37e811e816b0434c4c40a5816a0df412a872f0d761dec38b92312a1a58fcc1d8251033606a413f954b0eca0294a6583132cda5c1c14982672046415478291c9215a18bc83f40a582ca47b423b84790cba19a4052842f05320444a01803284ff02d43bd877304a206a4918819b2a1a05948f6983b0d7658fc38b837d0e5e1d9c3b1827f0b2a4d7cb83826b04f60ec417c847487631c5c23d8ebb060509fe1be80b504a21d9c3bd81a92462066c35d963f0e2e099c88f42518ef660ec35d92312c7e1c5c05a837d04a2552c3b292930762065c13f8d130e5e670c08d861d05464afcbcd848a8c3b11f432e94031bf10ec61be80b50ef60944aa5929304fe1dec3b987650e5e1c5c0d9856d0862049a13fc37d016a1dec38b86bb246258fc94983132e0e0c2a128c6bb0ef648c4b1f87730e2e02d41be872f0ece1d8c12893d92ffa5e6c1d8921f04fe40649af859504cd09fe135827b0c390946397983b0fd2065c0c4827f0b2a400c13d825105f24eb2128d22702f609446fc981684ff065c050872f04fe60ec68c859b0aae155491083b70e063a6c12281d52eb51fa691887e90b2a15b4bff81b28fd31cbc13f941d25261fa40d98549024d1fa635d856d2006447cb839115228e45942fe907089174f84c2a991b2ae109febfd93ed29a1049e182830b0dfe09b205ac77b06fa02d4918950d0d6e1dc4093816523da14e420e827f04aa122c14c87e90326099c76547e9824e059491880b52a1a122c0e3824306fa1adc3b88293053247b429c841d04fe01d43b9871704aa1cbc0da856d04ce341c0889735207602bc468448b86fa02d4918950d0d6e1dc4093816523da14e420e827f0e2e071c189cf4d04cf4e648418487160d049e91886bb2c7e02d41be86b70ee21dcc38b8255252606bc0dc856d08d6253c1898e87024e563c14c8e7f0546421c7a682671ea6443c20786bf26ba3a82133d03704cd0fe673f90371e824a1474c42679e823e1c0258a8a824f0c4ca0e837d016a1c5c3b99293035e06e42b6846b0a9e15440c092310d6e1dc412a93a71cfa099c20b83f92f360a4c18581d91e9a44542458f5321064e84cbe812689173d3473e894f206e3b6c8098f41200e4a1474a42678d6e1cbc1db826721c61c0c75c824326290c4e1be8773252606bc0dc856d0aa21adc39792e92ff509fe23c991f05323a3a05ac37d0b821d9c3b192312a1a1c5c3b980b50bea1bfc33590e3281e4c1418281651baa55040e38df7101e50640c08953298e382413f8e1485f314b46ce40b58b8248c435d963f0b8234ac0b2853900ea543491891ed2ffa1cbca1a87672586044447d87730e2e1d8c1be8255038e50642ca903b2cba495c99581b50a8e1c0c1db82f91ffe3ae404680b506263e2469a40b58916445413f8bdf124a02d43d487e9293e428c2fe909ea65706042aa932b0e055066961856d036a5934c8a925726be090c1599239235e0c0a695c5c10ee648c41be8d2b0ada5056695854b2ffe06ba695d7ff0371341e6838bd91a554fbe151847c9dbf012c76f504b931e) (ReplayFast.packedGroup 6 0xd84055865b0d760dfc3c395d10b2e1ad43a18fb91d8d1d0e23c8eed08fa015c75d436181561aec273837f0f0e57447c082671ea502b6385928e815702ac2999543303102ae29886bb2b4e14ccaa195a90a66550c0d886bb0a621d0c3c3872f097212bc040806f01e2483497296690b2e1ad41b080ad219e13f4aa780aa9f1319e46b247438a66550c0d886bb0e5a1d0c1bd84af241a1ae4bc94f8795e62bfc2ba8af49f031cbc2998f59b18213fcaa74ea581ca039c87a448b873a44c435f912685f313f4245804f05f1122e752848b1bc519b620d83cd05ee3d349f392428cc7198c33684809d8b3c8c8838ec51da93d5e98489929eab4ff4b4385169ea73dc4a478fca9e9f106cb5e484f9daa3dfc7918fd7109e22fa77fc0f1335d3bb623c93490cd2198423e4ead873a3bfc7564969812e25a2236cfe11dda11b4a184f4d86fe1e1a3f1d0ef0fc53d268618ef71e9e43d48828049295200e49c24eff85760e745ec8efe9e8343ec22690f09e5b038c91e4f17a39e4bfc8844b7fb0e24192301d7a10c052dee5bf8b7b17113b768e38ed3087a468276dcf491ea93b2e98394b133823352763c1b102d2176caff4d3fa4fa4a0469f4eab8bee17d43348661323930d66268c3b0afe30d26f4cde91fe50b1632b865f05550b0e16282c301153a960a981471f5138260c1859c9bd33f9435f8ff69a6b0e1c1c48b8e9a0f05347ab443388665b0a137c26f29710fb602b965307da4f5a627d5390d89043e08791aa937b099c8e5494fa652667ccce47e9880a270a3b4d1a7087a3b5a109c44d2551061633c96d53115032e2e584ae8147032c05193a2821f115478b40cb819606140c780cb030a043c05182130ed2165494f99148ed31ecc087872f0fd24a7c2c4991484270614065810f02ca028c39786bb04261ad42ca858f2a1a48c45ef91ed203e11ecbae8d348427061406581930e5e37a43b489bd2e2a56cc10995593076341a109c0a3137a17e42fa8185019617cc38d834904260bfcad997150326166c2df894e937b032c0c2810f01461cbc7529657253e3a1a3f4c10f0e361fa47439656929f484cce983bf189d18ee75c83088427232410941858196028c4a785890b7e18ec755872f0a6a02840c28021137918ee4a7858f0196162475585bf01461cbc70498db0c7538269d48e088c77253c05180cb2c9a170c2df85b71d4a3aac2c481b90b1e3e6cb3896950b4a5ff40f78ec711920bec39786bb1dbe0df434b923f2bd2336431d8e609d8f0bec3074eab81464a7a752c0a30e353a660b585389d2b036406f8e80929f1aec4a7923117bd3a1e2aa97549a27122424a98b2937b046c3a38d78929f032c74380a30e5e60eca8692311a26065c4a7871b02d647b4683494f9d0e37a43b480a3019648c44a78195032e1d34397859b137a0a64147827b203e4a7c8624e87a4623a54a0a92312a1a37a43b480cb01461cbc2cd929f1d0d3a560658e950aaa152cc1d80a30e5e48841fc4e959bd2032c1b080a3246254343b4872f0b363a1e38d80ad02d647b423d82991c1364546bc811a9bd3028ca144de3931e5a648259092875f0ebc2694d2b8f7e3612320c7070c81283637f86fd1c690ec67ed8fa50d7e3f3a065c3b1019616dc05191668c774e1c84290571fae42e410b81472d310ec606580a30d7654349188a0d05a2519439780cb307648c4bff8a0d2a1a1aec16886b70486028c464942b0c76059429c83fd0eda0a4c14c8bdf1a2650741d8853b0b2a34aa69ad6570e3534ae35d8ec704ce41347fa8fcf2162474478d937f028e041c31580970faa05d21d8c6bb0ada0ec4b8390852346472c8ef85fd1eb118ee0d981af0ada02f413d85490c752836065856f014628343a685690b36028c3a5874d0ad2519491b950d0d7648c45ef97ff0e3605ac8f68a5d297206bc17f8de9156a2ac45598aa926662ab2506d23101461aec5ef80cb141a1654133915a9a27106c66ed30d0a71283635d923117be028c4dec56d04d11d1e07a890a8c3b3aa476b86bf1d9d12367a88f810d7e3dda23ac6b72e55032e051827901950ec635d986b053239f476a9213137a3c8a140c3d327fa0bdc4b1427985fa1c6a134c2692395032e06585350b6e170c05182791f4e06c407a9789003e242a13cc0cb0b6e16fc05191cb014609a688386bf23bd032e05186bb2a1a48c4134981101960b44bff83810ada3e9a065c0a304d26044065856d0e8e61b2065c0a304d2604435d923117be35e4c35844b0e5e5ffc0d88279239615bc05180ca84f352e4140824308e9032e246910732d656447918ff91efe0af448a8097019509a6918950d3076028c35d859b0762152430e92d1035a1cbc168827904d2232435b80af285618ee08f86728c3b0ec40d286bb095e06b4133859b0a76028c73f90fb1eee3fd47678105057653321fcc70305de1c6a1d8c6bb2462543494983b11f4e0b421d8c0a30b364a4c29d86bb095e029471681b12996099c78d80971eee041466e815684a303bc48540a5a4924052051c25102ca0fe4128966d02ca028c05286bb0762043c30e877b02ca1ad429c97d50862344a30ec63b0d6a16542c787670a7260eca86871727b2105c168861d322a02b423d461d8d6a18721d8c77304a2059405186b5141a0ec4bcc8d1382ca1ad4397877b0a7260ecbea8669085e)) (q (ReplayFast.packedGroup 6 0x15b413c882e909f1a643a196690d761e1c2258a8909ce11e428289bd032a06640c8884e937b1a64544847907e21aec3a196690f0e02946b586b908fa34543388d2d28fa46bc1b74743814a35ac34c844b15121aec27387430a0614042cb85910f0e0a644c5d6f927da15b479191cb1fae415c8d191b701ba101c4d6952d0f9a571a3a1c0a505321aec54486990e8602946b584e70d720a64ac7847d08f21084282856d33523c8c7eb905723ba37a458b8b31168652ec33d86108e871e1c3b2872f0e8520be7d3979e8d331aec34c84c9105e1e1c2c98b9f10b328cc681482f8d322a24264853b014a35ac2738267209a20bc2818fcf028e262c42c80ef27524ddc2b048599f9e3c6cc628ff5032a064442c498b833206b47fa8da51d9d20be0528d6b04ce4134264853b30c6340c96a93ed233626f478d91cf09ce06640d58ff51eee025ca5d81051f9e05d428287d72362253c4174699814a0ad428c86990a02167cbfe8d1f13151a662b680a50a322f8c15a898b0d32347c3b882932f35262e133898a97c71aec3c38be29ad705a49764d1f8d361a7c585498b81562c7c0558b0f167205845a142f793160bdc2448c289a2b1234906963308f21414cd491cb1bd22d145a18b1716622b8424990571fae1c1c13a96233265340e264984097c727048ee4a898d76029420e9510851f0a3c14d8672815719e4b6a8904814b1aec05580a50dfa19a454487450f0e15b42c99840951302ac0528d79083a1aecad381a5151206642738d831a22368c68f8d6e951302946bc86bb083a1984334850317c654ca4c5c48f05ed21667bb8d031ad63f3a3f1c40105ad1ee620087b88ed303c45ef466387520ffc1ef461d8f622a5a1d8c5ab03810a061be903c82c315cc73340a58156069405240cb917e26b43e640a581961aec0b084ff0a06141414080a517be12bc078866307f10a0635d83b102c2032c5ef84af01e20a02246cd150ad90a0628285030cc60a0438d43b1819605842818f170a0a02ac0d5853109ce06b4775848d029a00e430e8e7f07621da43f190fb1e8243c42d5804f03825a643ed86312d391da68e891bd0ed216ac1e581c1074e1f6c41d96ae8fc7089c35f91b12a021ea415d839b225657cc8be97811c590ec6775848d029a187473f8859076243ec7a085ab0fc521668e891bd0b5621621d8c2270d7e46c402791ee82c302ac0cc80ab019606ac299853109ce05847ca86bb014a569c1d88fdd1e6a22fc3e687b721ce2f7c25780f1089652a477343b19d3a03844c58f4320b622fc0a282270f9a2a247fe840b208a5a1c81f416181961aec29881610762035425c43b1815606ac35d853102c2569c1d84161815605840d6861c876314cc29884e71d4a0ec268fcec51a3d0ec67488ea91d26051c35d81072b8e1f343db82bd1d163b5c5448157080a3a041d88ec89d4b14cc29884e71d4a3b1c7f38d1f8d762f7c25780f10896347a763c4e71d8a051c35d82bd05763fec7998a8917b2101477283b11fe13b1608395c70f92370415d95f29d4b1aec5ef80f11f4a0aec5ec8ee28763119c77f4161814a139c7168ea50762051c08381310f9237040b095f29d4b0ec40a38a99020e04c42478f56819702ac0d280ca919b041cae340cb9d4a1cbc2998f591d4a02ac3a280cb0b2615b2065c0ab0e8a032c28b84c90ad9032e75280ab0e8a032c0d681992a9615b407fc5330a6203fc46640cb81561d140cc80cb1d5b48142b640cb81561aec0654933929664c44994ea581561d1499c4ea3958615ec56a4de9b3522bd26d2c091299d347eabf8efa990b43341984c738e5e057ca97912093832704c0f8bcb16210046071801082331c0408c42f98ace0be24dac7292fcd001e06f800691f31a3447c416382aa058a21dc67b0875182e02a860a8d8319e436049a5809226924cdc5811335085e10b94d493330dcc6d24133828a04ca3cfc14d1e6119b63c2962e8cb7175c4cc44fd973e47ca270c0512465122e2178c8488df1a04be0446d86e641821b0c02d20c50d7e01c879e8657037c4da42f98e623d1217bcc73090e3132137c7c7117d09a63859400815702ac38b82690a621aecad380ab0e2e39c405582fd01561c5c739826f0a66550c05587170a620a0476a90571efe441c8ef80df029a089c7eb8ec51512119c20291b6850314ccacc8325318109be35d8eff01561c5c7624161857643ea055c0ab02c20674c0c41618d7602ac0ce837f0f0e058432d81a70cda39fc75195d11a3e0c0417b8f81062a490c92982f882c302ac0ce95a90d7612bc29880ab033a569c25c80d501e20dfc3c3872f0502139c0c8844b09c259a4863830105ee0c5492184fd1dbe058480e846d02923e420b0cead1f463bdcabf8fe481573d4c1b081950156196c35d8ec706c20684298837f0f0e347c7c6966902c21c0426684fd1dda433c02894b904de37e4151827d03ad0586b3495d106be058428b832b31850586ae896691bd20684245809f08de03acbc781610541122e22581a11a3e3b6c752848b1e913e3613393d09d8f3b1c7a9c36103426062763c361034202ac1bf86bb0f0e1d9c2c9935e86c30d84763894989925cdcccd89490ab53b1e1bf8361241a02ac35d85930f0e26f21b0c3611d8e062cc0c4ec7836259ec76243618d760d847638f532c6e1e1a7a9c37b1d8f) (q (ReplayFast.packedGroup 6 0x2c5c077826911fa242c3838279120e267c13a8a7684f303bc1b1826911fa5ec4169890b09921cc417a88af04f2140401a8b5d15c225bc1664b5d98362e244b7c96f25c109a6134837b01de2c5c0778b310a3203bc1b184bf1a3e242e0778b42859b2ad45ae8b850712526a134c0ef015a0d8c134877f125214c4485426986c603bc056853104d224a43bc890a84d303bc58b8c4b0ade03bc1348a751496506c4f242698a6214cc05680ef189615bc1b18501006a0b345a28ae1070e09a46608b81197a1c1c9ac4269968609a459f4c4b81de0d8c056853118961dfc494890a989703bc58b80ef06c65b7c6998b449833014402b847886c70d8c077c37301dd216614981d6859346dca9b90b8851f0b247cb40ef815a21640778c190e5e1de4354868d301e58cc99b85330a620b24165828f0116598c0128438983303bc05682c710b203bc3bc9337015a14ccb6f83830e5e14c492982d305920b2c04589071236251497088fe81df216460c8773274613ec0774c1990b230642c98b9f04f1306642c80a5040e2c7242cc37f10b1242e165890a90b3216405682c710b235b43228731099223f417a88af1aae21646b686452f620b4c47e85191832516c46b936123e2312c970838d1549312e4838abf1a3609e260cc94504f2164462546458c8a30626b6c859015a14cc29882c9059659aa167c2c90596022a166c2cd059e022a42cc37f014a2c740528b550e6e1c1c42c8ae704ea23f45684859814a2d5a13cc4c910b103fe4409830815b02b413c80ff06c702945a040ff81fe0dec07f80ad06c631ce3bc929e86c703fc05680a506c631cc58e43638992164c1b14c7381fe02b40529637091a2d5459b8b0d26c6499ca2d448d966e15cc58640ff86fe02b405280ff1ada09e458e40ff815a13242c996df091a340c25786652af625246398199035a069407f85169adb02b46b68279adbe1de439782789adb02b4052820698230e4ca9d420798222d54a2d88d7257a2b9c1038ad11a5b5e3c2cb8b0d2fde2cda103d45b11ae237459b82d5257a1c1c25f97ef28662c349728b4e82fb1c1cbf040ad82fa02b49ce80ad040e1324a064207840e34b458b4d5795b62c7c5628d61163134b6056848d040e2c8456d8b1f16020e1c2bd92b911d2481c3c893013249081e056817d273a34b405682071aae2d0c3838d6d0712609c5654d6d95ea1a14056848d160e1a949f5870f28c62b2a6abc20702fa34b4699cae116862bd41c38707071a1a149538acb266a2cfa696cb45040f02b42468207099205f428c940d19a7312c383945b11ae47c49158cd332aa2b649f18ad699a715ec56c8aed070e0e349568ea3266a2c2a625cae915fa2c3c1c3857b2402484495c48e58cba199436d420782fa02b45ac945b11be212c57f8685040e12345884207adb263441dc938f169902b60be88e519a602b41bd8b15162e15d458f89bd16024dc458d8c4b15dd02b6472837b02fa239466980ad0a6614c459c945b11ae47c46968b050d564dc459a92d725460e0c1c48ac9049a49d415580cf040e1802696cd5725ae655c59a8d33159102b60be88e519a602b425f85191686347e383945b11ba2bd443084db07720f0c9c78b3c95131c2cc7c40ad8aea347c5449371015a63f4a0d870b15f102b65a880ad15f92a262cf8b0f151263f4387943b1585347e25f844b137a288c2cf8ad328762a22669cb2106f6334a66bc3b9271d239666b88e506fe2c5c60ccb1515b6247458f48e599ae05f4480864516621c9c29985310a3230644de8b428c8b347c3228b39160a2b7ca2d9371070e235c4728b348c8b1a946ab8b390c8a2b7a68fc575097e347c48e941b15ad347e57489e915f9335e590817d120205f4669cb451676146425f8b590e0e516c46e886109b60ee49c78ccf969a373c57f4a878e7a2a1c39d4a238e1e288a544c5190aea440c8ee8717151131c6393870b279a4b5a056c6a101592476b8683870aea255ccb988e90a7a1e4448e4c4ba4fe4b5a60cc4bf18321c1ca2d88dd11ae21848f884db07724e3c6258387254631c49b88cce98e330941e18c6e9897601c5f44c199896306453a8c710d564dc466b85ed0d421c2c68f8cd3115e1a2c0f886db0952022a68fc4bf0e120f0c34090770ffa136c1a984dd10c5331661f83c319891916383945b070e191268ac3490115343e25f93192fdd26f694b873b11ae4af40ead1f1105905f61b98f4d014a14644de872d1a1e13242b4920d2f621d249e784af0cba5fec3168d030ac214040be8181076e00cc8f581d5072a0b12687c0a516ae2c7459b84bf16822b9c4f48afa937b26f42468b5717c72c745a08b5515f62c34383857b27c52a26897839d072e16c43c98760937b2c7439bcb55166e2d5c5738b41070e15d439b46458c8a499239bc73711d2255a4c5d41b15da36bc57b484f8cfe2ad2417c575166d1d0e57d848516191236246920c8d3303141dc95e91b4239746878d812b3635b21fcd6b329a62a5a13cc4fb07f109460288250814b0dfc05240ef8e5a0fe2052c0a504f21d0c35d86992cd21e1c0778051014a14c448542798d3209e42c885010a061d0cb3486bb0f0e02946b58a8909ce112c4c542798d321d0cb3486bb0f0e2a2413c81950332483435c8f4f23ba484c7c342798d32481442787432cd21aec3c380a51ad6) (ReplayFast.packedGroup 6 0x102c8c94f4d820624b27a4c40d1e913d1e01c803b1e8d3d26203840f233d3d167a290ff043242d27a2c21d044e42327a1c4090822466242cd70710b114ce299853101153d069cb89749e771c3cb844b5d845e498a17bc2f716b93cd62d485a720453cce8af84ed1f693cc60a88f2e98d731042428c6a922315c424789109dff4b5c5a741d5891216cc4448887252a0752676c71119d923e63bf86a711f13bde8ab85ad20513bb634586d689d313a42788fb08c0719dc3014ca180a2015c1664c63994216042bf8c62994331ac2c18ca09dd7326462c907719c1116e1ec88531142116cc37927096f71c342bf8b7a98e317b46384ee78e1a15fc9da4edb85ba0c1a1f4c6b107d2187a104c2090c413b5ebbc907a9dab0574a984e9da3ce3a74a394ec98e161592763c89525213b168a7914d09d63eb2752c2bb01553a8e1dc92169d3b04b4a4b4e93886e10d436c8032903b45847db84eb22d5018e3848062863b0b5440e831c913f0f6444f4739a6ce1ce43438ab49d231c5416a88c68dbb1ab416386dc9d17220447089049d0f4b9c4718904990b32148144e678cba199436b4de79bce432a22fc45f31793216889839d21a90cd619a8c849cbb1e7c7c78f3a9c97086c112909097fb3a5406b8eee92d3025c06e8bfd12d21214b1e4e35920a516c58e4cdba3c6336a08ec11d1d0d38ae36a93109903675438f4743a7321d0a3f2ce2b0fca3202715c7e520a1379e9a8906b269a3aba6d9c41927f9361620c97708da74de436982909a6737c4b5a494181f648ea198c9410661336e88d901b20620e7486e4ca9851a00acb524c8f8cbe199c36d4c81a0b2169c8264c47820a5b04132427fa04209fc80b4c35b31a436260bc6d50f0d301e08296c11b092ff606b89692b1252a2404c0f5223220225c8cf1106092dbe5b48b6f170d19fe33f9804971341bc6f390d0970347547eb84ed236d2df6083962c96ef128c2549042909f213c8c14a71912a62e2485c6b925d1006e00d994285ef0bdc4854a6f95a20e2c5734a61880a46a2049c09501261952510c27b1c55213e8bf85a9206515165e3875c876f106420a83b683cb079418144478d0e213a1a2d17f22f216b481942599c3a0d146998a61088e53e401f85452d9e330c66d8c9119aa31345c483c3172205b4bbf8cf110fe212c12c86bc8a8b111ca7c803f0ea22ddc33a865d0cae5b3c5c896cd02da38241c18e891682650c34e82bb11da23a444a92951a5e1b142418b31144215142629881190128862128429188e30949f78620888f5b3ca7c803f088e32ac60d8cc319b6324466a8c4d171208ec15d86bd0e120f0c86988631b6604847b4444796ee288411d8c3502da111c0da80b11139111e65f8a6f14e231246688c8f2c76111a510cc0d180e2fa45108c1719522ff25bdc69d251d2dde5c38b8116fa2ddc5bd8b6919531a74386928e986b0e1c45a92e711e232a421d8c35328532a665498a5197d38b657a843b156534ce6998a61a3d22982700d7cd292937b624792149a6716746994a6194c20d126d0cadd16562bc421d8aae94c31d4434a96cf1bd229846d04de9b32236026d0c395227d29861c1936114c259b4a9d4d8185ba0d0cc3b94569adf2b6c57183c315ad35b61c38ae697c719e434e997896bb0bdc66d4345868a1e1c8b3434596ba47a41a28ae1068a2f8c5a28b43070e44fc1ca9335167e2acc625c6a10d0e65e25f1c34516ba1cc46258be29ad74b1c4748d57a40e1e449804be39e7e09145f18d5715c22d141c38be12281355e12283950d5a0b1c6ab970e86a70d4c4634d57a9965d621a2cb5d23d20d1268ac34b1a290d161a28d33a2ba409c2d49162868b0d1468fd15d204e16b48aa4345a04e459c36a90d30b420e6c1ce84a3095244fc88883450729334e68f8cd30b5216ac8df4d1fa09e414c2d39046810f021cc664b8b8d922e2a5cdc2231735346e122803299a7471c2d691d29983146ca094c4bab7e16825f1c73125552ece2ce8e8923b92696b3c87b113492e2e36780f710111b8694b86e0970b146c78e4b5d9d122a4e2ce916294d326c47844a21aaca306a4b7c0f131c10f3636483cc921731642428c7c8e6f2a4c5c5901c8c8f2ecc2c08bce8c8b15d425f8646879b1b3c3394363a376478430a90ba85eb107436d42cd8d56120213cc41d2dc9081e062840b07fe392a056c37f04f202b406285f3040e0a3e5108a6907862792103c279040e14c405683cd0cc21964052828f059a1c5c17a86db2a8a56a217ac0c5007a17cc1388d6b0daa57a47378dff062a3674cdc81530002299ca5242cd815a39c4147c207015a198433486fd0dfe1be432c85330a6206ac0cc81ad0ada340c281828f1c6909e61038531015a198433486fd0cd61bfc37c85f30cb217d4299827901de340c0f185030b220bd40d58199035a0b341b78383051e38d4497893529362512166c2f5035a06640d581e30cc21bf437f86f90cb21464166828fadca0a3c36d42f5a44201bc258862c859b38d4669891a84f30dcc10380ad04f21de432281e284f302b42b68e70840f0dcc10342699bda0e747004207815a19a410380a50a3209a42c98d0284d3078c3348d030b222f8a103c0a51682029458e82070e6d02b613480ad273a0d8a056c26906c603bc264940d015903be2c996de815b02b40778363058e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbec00080c5007a17d42fc834b06860bac97b933f0b8e3554160851108a31e643de80c51cca3534a928d68823f033400681970e32047c68087450efe1384cea83f59bbe03142f98cff1b5a4974711411f83fa0034066811f0cd217e42fb856d124a3a6c650807500de12c208fc5f90bee15b47b48e9a819b03340d980cd1ce200341fa811f1b390fd636a84510361047e06682fb000203141dc85f31cca35346bf8e6f081213640828cd933722894c7240cd819a340408f84e10dfe0c2208fc0cd0e8a1c62066c00d03fa1bf437f811f0ada5cec06687190176305a066c6ff0dfa5cec00681fd0e3202ec33586ff06da19842fa85f90199047e00681fd023e1c6436a8c170dfa1bfc2b684af0b2a5cea08fc00d03fa1c6437e86ff0ada5cec05d86610cd617d42fc8373019b0d0c6e840bb8ef25542006c1fd1afa0034ae080bb1f1603142f9828f07ea04046ae8e6481773c4c006c0bb03fa0034aec8e6b0a963ddcce5400d817603340cb800c819b066405dc11f3396047c73595d9019a08d40fe80c507721d140d686c70176014c0ae837d06861f7c167841f06bf143409f40bb84e236d499f82351afa33dc0fe80c5007a01646aa86990f32370405d825506861f7c35d8b9b294a36dc69d8d711b960d7a3efc7872ea21d9c3f740bb818a57c405d8d7a8d8f580c67a411f9b3603346be8cf7018a00f413881ad19d21fdc6da8cf9267e4b3a066c0cd0e32672caec95b103fa198433585f50bf21d143c3876706860bac15540cd8e3207f433486fd0cd61bfc066811f06da06bc3ef85630d8e374c3b9856c8fbf06bc33586ff06da370c33086c71ba61ece3b382aa8d8f06bc3358dc30cc219641428d3c823f03346e195db03fa56c4535815d040635f467b81ad0fee34242738343027d03360fe86ff019a06bc08f830909c303141dc86590bf208ccb81411f818a17cc05e828f023d033638c95b103fa03141dc86690dfa1be42f985f50bee06b43a2828f0ada1e1c08f8a0d3082164c2ca83fb083e033468a4203800236640748d8883fb1c7c36381fd0406064417f84e1031e462c38c87851901138610186c70cd61ecc33085f50bf20d0c17582ac84071b1c330866b04065e046e184e10565080e2d28cf70e3207f46a582030d8e17146a981b904e201642e382c11c7e081c6a38d391cd214a443887df0382367269cccf71a71354e2f985f91a4e0654a4e85c70582081c6924d4b840607f467b80c507721b1c2d285f30bea17e46a581b906960d0c1be82fb05d60c6c99f92f7018a00f402c85c7058238fc10396989a971c640fe85c519ee1b1c2d280c5007a17d42fc8d2700b2171c1608e3f040e351c1a182eb1cda1e64b5087bd1a960f046b34203840607f2363c71f0d8e07f438c85d11aa637de17e81b49aa71c640fe85d10d8e350e0d38e1c8d8f1c640fe85d10b4a3c4a288ce45018907f638f8d7d0b4a17d42fc8d4305fe38cc0fe87b3032639f41a182eb28724cfcaee8e1883fb07f46a182ff1c6616942fa85f9036a1c642dd834302520baca1c8d53267e1bf42fa85f700b214446aa86c71a8e015c1fd89531bed05e66a980c50772363c6fe8cff02f235da719c1fd1a8606a470e4e199aa634e26a1c1fd0b4a38cc006cd7d018a386470a8cff001a350a719ccf71afa16942fa85f91c66349c02c834305d639b46aa81971a7135769928d4c9a4b016406283b91c46350c6d68d5d1ec2088c6924e3383fa16946cd4dd38cc219ac2f985f50bf20d0ca4e8dd185d6390a6cdc0c51c32350cae98d7683fb07f438f46c79afa031401e86c683fb0bf40fe4d539c72354a69cc0c5007a5a646ce41fd83fa1c7a3fbcd7d018a366c6cc87f71a7134a602780491a511b1e3638d091b3535f606284070812394a69ed4b9055907f62d281fd1a7a03141dc95e91f1534f60fe85a5032a3c4a0fec0c5077257a467b85a5007a06640d68d7d04e233a46da933f19f201340fe8d3d1b363dfc71941fd9b6a03141dc95e919d209c467b830d03f936d637c8055052a370c50641fd818a0ee4af4933f03fa33e267bd5f92c0933a606280011d06366c6cc87f7801a33d20fec04d018a00f43cc879b1b821fdc0fe8ce9001e36d4b408cf69afb06b406283b92bd200f42fa85f91cfe0d0c17595db19f2013469e8d9b1a723dfc7c34d3d8bea17e41758cf9009a031401e8f8099f3031467c8dd31ba2003469e4d09818a00f43cc86c71b82394c6be8a7f1a113e2e0628e651cae35340068d0a9f0f05447194f81abf25a627bfc0c5077256f27bbc7450ad9354e6cd814b1aa53556026804b1aa93366aed834319b10d4635c83509ed301d403784b89b171a34ab74d599ab2362c0a48d529ab3051c0a98d589eb3553428492569eaf1f344ac4f538a125032133c74304cd3d3e027804b1f823e2c2d68fc29e7b11a42574e4b9c96425a79ac4152b4939161ff84091c8924ae4959289127d099e1338b40814b02940514e8f8d521aac2cf4d979b2e3a3c23d4ef7843a3ff20e9c1d32fd5341e77b81531a0d3bde80e814f1e793a7e8b4907322923ad474f4e5da9663cd477b479f8f3e3972723c51500ae391a7a4d1bf1ee213648ca4f13818a35346bf95d31cc9229e5f2838705ed1146453871e821f043c22684511e253cae2d3900c9cbb3e3c72e814b1e553d0e7a48f432386) (ReplayFast.packedGroup 6 0x47e2689cac5071a2b6a67fcafb15de34d467f4d11910223bcca14d0b95f62b041c48cfe9a132c84683d93728913406720897a99ff1c1cb7b8ac099f32a6475444e99d8a13a47994cf787aa0f649f48b5099eb266c5824ce981e24e9a66cc581161d00060008f5299a300047ac4c8180024d2263ac0011da9202600088088da700043694c638002423a623c00131fd30be0009118879b00041e64c17800255325c5c00117152ff600090ea97bb0004a98426d800209b2325c0010c952f1e00096748543000415040a9800202a25d8c00124bd295e0008a5692cb00044b2496b800225aa4e2c00113891b3600086cc973700046b14b87800253a247ec00111f92dfe00091ea94d70004bd84a6780026302532c0013185289600092c086c300041b04a0d80025bc24f3c001302d263e00097aa92fb0004b9342a780020a9a4bdc0012819234e000966690330004b27446180021182148c0010521046e000811a8ff70004b4b47f7800259823f7c0012cad1f7e000958c8f9f0004a9747b38002553a088c0010221141e00085068f3b00049294673800219ca381c0010e051bfe350992a896b160425a93628dfb2ba43fd8b508df355b456946d7a4e6650a363c3a907bd1a6635696f48cd700ac018843511a119a621896388cc30e34ca74659965a15fc59c45fd85ba0cca2fccb35014e2b222fbc8c9176117d69a597348be70e1c56f45e9a9fa2b922e3c43129e914b6ba58ac28a4713648cb45118e0e6092286c70d165113861208b20893f2f1c93d40b9880e02e222fc45f08f111be0588bfc88a303f4715411f8292047a1fac5310e310efe93f967711650c6e024909486331c242374315ab2e2dfa160c4971a250a26200852285031c5418c404582aa011213cc039226909c601d8b9a84d31c244f34207845a37920f1c6b512f5076e2018efc834315f498141798d0e206208fc21b217d0336201924e818b1c2446940b9887a038cb408ddb093d016607e841d1d4d00360488c46800300040068e1c8003003402c8001033e1bfc0bc830480b31c7c0068e1d0002059c38c85d525da00040d1800d0cd6196414484e107e9003600680ad000205a402c871b0bb648c40e34059801a1c5c02c8e70801b0004006871f0e32059c2ee9542801b00040ce800d0002069406283b904e217cc0d08e651cde395c6858d4d337210f426c8c2e801b00040ce80010e3e196433086db05f60694006866b050e03140c58e651bd6395cae88d7f1a9a342c6d480e119b225f426c93be80b30694000400d83420006006811f019a196c08f81db0dfe000418195e704aa17cc2fc949d04d201541608057040e011c02981e300a202e402c81931c390166062803d00b2356414042698002387413c81db0002064c0d4954104d238c2160c2c1045208746e242c19c06086c6eb4269823e00040ed829904d10a063ce87a9018a385467f8a7f1aed09e60ed81e3023d09a62968d8e84a3172c7568bdc83b7003400081798e2e389a08fc00d019a000438b99c2819b389c000c5f50bee0034056991b02f2081c0ed865b0e2e00040d380cd04e2047c0c880c51b3a395c6ff83151a1635fc0a9843d0655080ea8682d08003047c2fa85f7001a02b4c8d81db019a09c4062803d02f21c5c10192312a1a09446ce8db91a0e39bc0008b9b0d7602943c342519a022dd4168420383b605e4006865b0e2e047c2fa85f7015a646c06682710b4a031401e83b91b3a395c6838315131d076e00681790e2e047cad441799ce2047e0d5811e815b14bc056411f801a047c0ed81790cb61c6a0bcc5f50bee00340ed85cb015a646c20e86610cd209440bc82030ef254ca101c00d03b6172c05682032a1a17cc2fc8dfa840700340ed85cb0cd21bf40bc9841035a02b408f80c5077219ac2f98659050e0c6c744826882f300340ed85cb015a06b40cc841d0b96080c0bc4251823e3812101c5cb04f107f61e18b4883b7047c0ed81e38dfe1f3a0edc00d023e1c6c2e687450cd21bf42f9819903b6078c14081fd0ac615b20fec6610cd61eca0f1c11f0dfe0c1a0edc6590cc21b6c006811f14ca1c6a0bcc6f90a7260ec0af8a0c823f0664006811f0b9610740568e98823f003417d87170bea17dc08f80ad323638fc0d681791b6a4cfc062803d1b4639846a88d831a22053489a41799c7e003438b86610cb21b5c062803d077219ac2f98203050e35e418d81791b7e39e40de8b9a82f319ac32c8287018a0ee4af485f3170e31246688d732b6a0f0c2fe81db1c7a353a08fc00d0e2e198432c86d705f603141dc86690dfa17cc2fa85f70a5e14d42db85e932363aac2b181e31cee318c0d68d791b6a09441df894f33a631d2006c00d0e3d033669482951c6d0036006811f0322033470e411f819a047c0da82fd0019047e0668d430019033600680cd035606a417f918b0e320fd411a86d52ebd033600680cd032238740068193019b00340668df7001a047c0d599ca823f033400681ab068650e40bc40cd823e03346ce411f9afa003417f81fd018a00f42f98001019a57047328db91cde055411185fd14ce5a62066c1a9001b047c6ce811f019a003467b850d0372047c67b800d019a0004062803d0be617d42fc8d270b8e0b0471f85110d320d0ca4e82eb2bb6114234cccf7001a033408f8d270b8e0b042888d250a1b)) (q (ReplayFast.packedGroup 6 0x1aec3a993d308422bbc917921507aa120c5c982668a7f04b467d8af2865704b41bd8bbf15e200fc1a689f321be31045dd8c490e1a15fc3ae88ef0f2623a494a88eb10d2131429f990f0a7a30c4216851b28224abc91785af037e041c20081730936216c3ec412d95ae04b41bf8bbf15e2231437389ad282e50d42b5803f18823144624832b12ad26b61bf803f0e1a31045b6857f04761d7447588e910c221a4903934706aa1ba44d68b6718911b9e57888c5097a0dfc396984d0ad261d4520868d18a22db42f587092f7e2eb41a08b6d15e212f462887090bd65efc3738bac918b0dfc01f8c30825b2b5c5df8af10e1a1a7493e88ed11d223c44028895240e1e5409688c513ae08845b2984d1856643c65948c5977e2bc45ad89e3309a23124f1c70d24fa23c43ca88e9240e23b444a880513c62d9e3c098da93c72da44f18220918b1c3493e94170ad623125adcaf1097a1c345df927d11e21e54474920711d621a44768895100a16942bc851b245e635c1ea822116b62314578870d0af249f44758869245e0f542d288e9252a2d9a5add84d0ad261d45208657156a187c3148b6a825b2bc43868bbf24fa23a494a88eb10d223b444a8ad706fe1c9c6978c2116ca12f403b8b690af24abc917812d07aa30942b48a411b022ad45ad85eb0e12649a612cd2f16d22bc43868b678ea62d9cb8488ad16c631ac90a4c218e1a49f44749295282e61342b588c5185a30acc8788ad186e3082462c8e9252a12f44628c3b0afe643c29e8c37184923164749295242a0cac46288ad084250d4c169114918b50d461e432b91d621a42bc870d255e12f443088e90e4e17ac38488c505aa3802110c69d0cfa08ec44e82bb116a2a741cf86c5074608842078153065532ce6108c3727a531ae210848317252fee0b68864977f0e241c38ad730022b025ddc37b00ed0de63b9837897731dcc90d4ba38c1e2e349f3971c972b079c68049ad8ae21314957851b2f9a137a4cdc3871885262e635848f0912308a499c2e12f7521c61c48aa48dfb4ecc15d92b68493092468d46f981ba113c4d641e9acda06ba0d0c6f902121734cdf85670df2042429781a1014607a443886fd1676342457f46fd85d21bf2438cad50d3a21c44c541a18df204242b3852f0b6e173428c8ad1126601ec9fd81a092672c7459b893316ad21ae4358cec93172e8c5dd8939177107a62b386f9021214bc2db85cd0a3207a403d93fb01462b440d0ccb3166e2cac58681a1169d07a637c81090a5e159c0f4898b16421c1cc6a8ad515d648d4597498b8dfa1c1c43893612ded07a65ab81e9166e24cec148b2a90e32b24c148ac68dfb657c57783bf162902e604780b88df30eec29b85350b961e1416786de8dcf2f1c6c04651978e54ea2a1d3fd12c506861ec81a085630ac467a82b1133615fc581450f8ade262a271c97d26f24bea1f8c38915910eeec80810886bb5d2c5ca43198d26621a174c7071a2d07a65df838d1801073615d823b2e9e097a084c5670ad6073459c810903d223242dd978e83d3073408487530ace2c541208567162a1c1c56481e9164612f491a929f15bd073608481cd05d21d4c2b5974d11910ba62b58b550ea615ac174974d03d22cb457e807b161e15f49b1887f10a633dc4ba42e98ad62c7a0e6c1090ef60732107c373284507360849743039a2c7457d870700f62c349c98b2a839b23240f4867900f64a7cc6e856f041e07346c38aec839b0734c6e420f80f62c045898e8b31e507a62c6963327f61794c6492dd082a5b4c97e936c839b15bca0d41098ad6159c0848b390212159c59b81cd0212159c34e867903d2083c56f8387071a4a9c56494fd1669083e37187070aca2fea0f4c69d0ace2c5457992a111ae47c4ab6943b159107360848567167504262b3856b0e3216ec2e88d2507e2042457e8b1f097e10945aa8ae90d3a19ec9e98b2d070e10ec6888abb19b207341078b510dfa1c2c8fb88e9252a5dfc32882dd06860df438493b7169507361c384bf0df22b4c47688eb11d20b544258861252a481c1ae816d06fa0c64a1a8b4a82131b9cc14810919fe2bec56b8af10d3a617c576820f15f21c2cc9541098dce60a438393730b4a1a1494d810915ce2c34595838d070e2b44953820f169d042695088d723e24a6c34298290e0e150ca7e869d2542237c450884b112e235c46e993302da4a6cc1489331a1604245728b0b08762adc0e681e91c820ba41f5850e83d35cf40ec81e929022d1a174c0331c8e043417441cd817a034421941098d3a21849308685084a1c1c25f85ed0e165b44463992b01360734084817331ea1f5c1dd887109b6138cc7881510a51342e56e8ec91651150e2a1852d2e964d849538acf2aee4ffc92d8d268dcf2bbc94d8d1315b62c74580869d077e1594caf870b041e2c6a1f8c56b07e22bf42b58d2507e22c7c5aa869d16f62cb4a1d86f911d24a54bbf816d20bd0fc669285670ad64dcc1f886e72876342a373d829326605b4373905f16551b9e95088d711ba64cc0b6929b0d0a1094c148707097e1b9ca1d92a111ae47c429685432e9634a69728ace8dcf47c42f6870b25465b444638383046e5f222a1d74b158d0fc6577943b163a1094562974b071223a4b7b92950dce26142a1420f8d624ffcabb83f1041e349e2668df89a4b138438c4d119a22) (q (ReplayFast.packedGroup 6 0x526c59f933506d62d020bcc27515961a1c0bc92a70d3a2cfc99a8b40866f2d0c58b870705d22b8419b88c9159611bcbf08ab288df0ba4570833711922b2c16a93a30ade1adc5a18b1708de2cfc38986411662603c5b08b2488df50d459e833706d65d045a0433796862c5c38382e915c21de45a08337167e11bc56597e1156650d41b58b3c88df0e4c53e436b85d22b845a18b1729fa2b2c1c28af5327e4f1458392e516490cde5a18b170ef22d0419b8b3d0c52658457a433785d22b845a18b170ef22d04c9a88d724561cbc383943515663e4c11d934704be2b2c0ec8ba285d32c5c174836b08de31cc5a042e9962e2d142488b4105d22bd43558337110223bcba5980115951aae4948b4509222d0417490df16622c5c57a8b7b20be2c92248d44906e6060c598816d007e2d0c58b993315e911be174980b16890ba65af875305d22b2c5a18b170e0e230c0538b3e85d32d145a182e9162d0cde0b681832efe2cc2192c115284109de3ef833684e3105c2db94f6826704345be813c823f047c78481a51e45047e784811f1e0234dc777827102660bf476c427180e63a54072937f000a09dc366413380a63b8c0a3803900ae3c5402a8ef300a63b8c1e081330f8106ae35d991882673bdc794411f80aa014c7718c21023e06ac0998ed8835709c4740803700ae3c54192846f0356101479441ab823e01540298ef31dc605240d581071dca06447844325833e3c8a138c1a71e11047e19280531dc6015477982710922204c08f449180ae3c5478d840100aa014c61088f51dc613c479384ed1e3e3bcc10d81492b222a0c9668eef0b86267c2488990864b014c02a83390bf909c602b8f1500a63b8c2768f1f00ea01c427384f11bb23c9a099d491026506ae10d83171259055ead786ab2b4904be1d4803d009e088c036882516e6123c138407d809a4ef2002d107000a26da032c0f32ffd001686c800500fa3f9a002d0d91a7600140d59106800b3374754809102da51848808cb31ea204141928fa5000a01941fe841d082e43ec878939b2b361ea43d287cb0f621f4c097964902e6351c77d4065a8c244040328c6b1d3100168648f51020a3aa40488c35000a33748748cf52cfe34ac3eb81750f6a0f0c0b6939b21f62e4ca30910100ca31ac29c89db271e2cf459381570ae24422192cf5119ba05b4a309101037601946f9815f064a432467b8b93986a05b4a309101083a105c87d910b21e24e6c94e87a8864b057c5c9832514cd33de29c80ad035d3376a309101083601946358cdc99eb34ac3d44c6ba8c2440405690d8986b518488080651be630d2002d461220201946f98005186b039c06f80d921f63aa477d841d018d001688381ab000927d6b369439134713fc60b4005a8c2440465980651be63d4401c81052ca2585c3dd87c10fa6001488489f50b563bec87d805101e21074b71846721e2031c754809102ea15c469294dd0116057c7d240c798d6569a002cf51020a59443dd87b10f8e1f4c88387c10072055c87d8d43018e001404880971d523bec67b81ad1c7a33fc61a40c7996601940b981750a76031c77d859b08e643c45418d471a4e3e944d194a719e9351e1c290e119ff33fc8854d43a8c24404273850329ba3e92063d46122020194b5380c721e2112cb744157a8c24404032841d2dca055c77d4d3d821a5afa69dc1ad220d34e6a9594a89a6b0c5c693c1472955349610a8ffd2215344e027803d07fe5a62685c155082216a4b4c4cf982aa62a25bec4ff0fdd01968838065136f342c80a48cb84523ff2032c5a5196626dc7f381971d52232c4db8fe70376159c0328fa5322e2df4a1d92f696fb014c0af83ba936f32cc2d28b7d2b9a26da5becb7d1ea206ae0d590d896fb09545be85a506cd2df606f80d91d5252e477d49b79d5206b486c40659a26441c4db90fb0b9644042dc910909d640540a385a516fa3d4408192690f8e1f6c0e0806513412df60c981a919f23f9a4dbcd25220e06a47548d251a2640540738147220e16940e087db0fba1f1c6e08d352d0243a4b4390f116fa44244db8d2696fb441c0c985b71fce2df48804d35a20e0244693c1931fcd3496689901501ce051c2d28f511a3707043ee8d178f7a0f02689d1071a17069486c4d0988c64f92465c8cb1df533fe10e82a3212133de2068401080e440487890e908e614049f24cf58546392a659cdf302aa054c0a3814d220243247d28f51287259b4192c32509fe1c0a635d37912fa52e251eca3d1dc131468ff8f7c85db0bb40bd93c6986f43047248bfb87062fea3bac68d0eea61b2618c29326f930b648d8d87124530ae056871e984b48e40e7968c98433bcc18b8ee2977f30bcbc447cf8f9e1e9a5d6c3bb0bc12e4e9b48bc696d70eec2ef425f8d0e4eccb91825e96d3014c9b74b65884a1af411b939089035a1c7aa85310a2911de240934308ed1d2e58b837f0e952d6e1c194288e971dcc57a874d0e9648dc2b48657167a41e4598436b8ee60dec1b5874b246e2cc457a865720f22cf24f1d4170d2a5a2a110c43b044113ee27d80a293af07c445749ad870200fa462c1ab060d1b9e9f485010e3114fe15d8aa883ab15ecbf7888103aa0e6c3b0432b87160b542f58709118e23ac93e412d825a0dec03b8af50a7e04b467d8af10af21694386832b177e49f447588690d3a) (ReplayFast.packedGroup 6 0x164c3bc893d02f2244c48f8cef1235170603082810ade248c48d941b121d16062b6862c8afb1b64c5e4453803e00943e187128503114c4a28773050200545508a730b02296c4f9862d0e8a28b44af8389070e26acb6289cc850300540bc87730afa0a022c8c8b731710a0614081d48b0315a43164281850201bc02b805500a201cc2c082d106a116061c0984d121e1a7449184250f4a19ec02b80511096225422298b901620ad46cb4281802a0a04030457d891e243a229c01500c21dfc3bc8311945e2a8c02b8035152a29d42b78311148e15bc02b8035152a4b5c476884b0d421c2c012807513ee0f2cc7c938f14be2a142c898d114310c4696b88eb10d21a8402b80510a3633b450c98bd084210c49e98a5e850318b42b4859e802b018418884530b821e043c2893d128a19e42b792d711d21e44476889511421a8400a86c31a5e0a0446797a30afa50d49b389ec8afb15bc4b089670b0a1602140c2b526ce015c02a805106a215f200ac56f25ae23a43c8870b00e201bc03980750c5200542be85870502289ca008a4e8503014402b8a5d004a01d41e59216802b18a42b792d711d21e4433c80150502161438f83390dc22e34a1a86248dc301c4037807300ea289c6c38a4e8c4b19e42c08997057225822c0c7071b0e4ecc4b6457d941e50d44ff948312b90a0651d9435143a520c4b340158c524b5c476885307b225d45c68015286a27b200ad2d711da228493883d911d21e444758281002a265c4b0831705710a06383828127662542229c77b14f90c469b58934821f58d445b8d2e802b01bc02b805100a601cc4b082d1057600547d04061821e1dec028805708f2244c087806102f21abc02b8923126a2e7c48f857707b246b4244877912790186030857302f1018608786af00c2015c188857d0b0212248d6816108a628a22c0d6df153e28b43838d871b5e343c33a8ea3150115f6030810f0afa0c4402b80530a3214542c087791485160602b80530a32145408786af147e12248d684539252114a2bec31100a2015c0298a3d09ce15f424480a3142e46b22bec311098a139c35798f310fa21a43bc8a9107b21c4457a84f2862329d4b6f8b171a1a29ca087c0611322043c4a283110b0215f43709829162d15f62be8a7709ce01c402b805100ea14e45c28a308b030c44030810f128a26442c08a77149215cc5b4851914621c1c6d78d0f32062a341dc8a788b03018408789451322160402b985f1486287401a93f10e1628fa2c0c10f00c226444a2858100ae01540298b69252e1c5c312999509761c048fe83330e1e1c2c4d3431180c2043c4a2899100ae014c18896fb14924a6c578431180c2043c4a28a7d3052246a087c061128a246c4c8807100ae014403a8707021e16944e98a630af60c4451a853917090c4602b805500a62da438b99950c4a114c25d870114aa0ccc6388929133a42a4188912493a7666c4e9857b0aee29224e9c07500e2169429c805700a23c7428d891e821f26440878a771496666c51b928711d21e4495089e4821f2644491805700a2159c087499180a2015c4b8c47912250a3e501999b140d0186030828e9253015402886151de2113c857445380ae01448dc8f25089e4732147c77303ab01c4037807300ea59aa030c78100a2015c23c805300c227fc504877f142a1a74147851503aa146c501428f941227fc02b805530761894ccd8a11140e2a244e941d580a2015c23c80530a2a280c2bc90fd238101863bf805700aa0094028805300ea2acc49481d533362da4cca85190e2e12ec3808333079601849e4828f08a6265c5118a1e88a7114c4f083c314a1114ebfb8a2313210756028805700a628f403880750a723c744b88af509123c648d684ed08a628744b3984d146a2bc43d281d51d8d25c64b88b17146e613438684b5149524a6559806f00ae014c039825505a224a456585190a2a2c1c15d8a72960f0aec57aca430a3628b2565c06f00e609541688ab31252015c02a80511e3a60ec15d8625333629cc5168b4f3356296a559c57b0b06160451b999b149524a602b8051125243b253ec241146117f61a185fc8c4f167c313859c93b74e5439e49c9967615a45ac47418d0a633c3a049b78d3e62ea4d9c5732661267e3b9871c925b1dcc38c410f821e6682494cef9089e43da23bd24708ed249e2d58f2a92435f34957412786fa02fc68a83051d76049a47aceb90e05231686a90d10b5240220f2c0291d7234540f240638c52018a461cf69183120b624789c8903308ec74383548607231418148138d3e108c24384588faf346438c47d3870e257a3e5c89b24051e962ba887f11da248429e476f8212177a3a4c4152a1d1c4e4d98b7e8d9b20644a946ab836606dc248c0f3038d11be1c28ae6816702cc3a4436b854602ba19bc87f11da20b2174c7730edd05e60bc82e912022d02174c17905d21d2c5a242e9866e05e41748ae1124e0e1c34e927b11da23a44788805112a481c3ca822115661a541c0984d162e2cc457a8b65286a2cf2110c69d070e0884946433786d62d140bc870b167e23e45a082e915c238b40bc836b168a1c2c59f88f916821c3c565870d164a0cdcc268b1716622bd468892bb303d0dae3a58178866f05e417498210ee62d6a0bcc2e915c22d0c58b8707066e2d14c108275159605e45599435167a)))) (q (q (ReplayFast.packedGroup 6 0x519c5dd894481730e0c1c484531205026600a856f02da00843a98055008e248c313893525ae23a494a8541084a243a023c56f02da00842a58183120e0e1c40d8945008e4b9c478994314a5011e45a984d11fd0056010875300de01540288073002a0e0c1c483870502240c48382a9280a0b4200ac0210ea601c4037805700aa01cc03a80471246060c00a8099072a479c3008935216e46d430a91da802b002403780750ace154400a84b08133015c028805323063eec8b98f0b09e2115448f920d1225011e0b68021008e05e4432891a808f015c02980472df6247a023c02100121c3426288bd2ad21a7448984a5127900860ea80210ef61de4004806f00ea12dc46186b50ece0262010c02103aa0024023806f00ea01ec259409980aa014403982a90566090cbaf404780125b7c2df8718804b3f8c2594021801201bc03a81d50962008402b80512c662fcc2b6983b12590086357805700aa0b2449a401f80ae014c5c0401580de01d465084b8801300840ea8015003e002490d89448013002401280210e6a1602004c90f004a0054004893d00ae014400f804714b219ec34e807100de015c02a807300ea282424790b12362026415a86c5116e47c4ba589950c02479c96b8a1081331a7402a805124960aa4508838325461854a9a4047803e095400a8009127a19ec028811f00ae253c1b18423090e15bc72f8099008e4a4204cc69d0e4e22e445b88b123e202640e5974b32864b5c10283870fea1e82023c0150012015c028894f0ade24f42438363051e007c12a867b004a047c02a82b5057e0aa41c18a3932864f544768bd9028e22540b7915b2f4609f43179080803f0054004893d00a2047c037805700aa007c03982d10182001415d835112ba2f640b7402580420754487801500120084012893d02e2306405c80470ade0e0c1df994311d21e449508a1e82e300540048021127a00940b8988f122505c62b3817100ae01444fe8a3114c6506c2b78479129e286a0b8c56703f64dac0b841fb8ace1c2c4918679253207ec1df940113b107ee02b80510ade25c20b8c05700a227bc52a83bf253615bc23c8a10804b24f401281710ad6159c55189f7145e297c18882b503f50f3e9b58a948623015c02a805124960d4454a8a190e1612d20b8c025127a014408f805700aa05c43a789f70cf607ec15a924b06a20aa454a8a1907064a8c24388ed2362225418897a283f71a7402b805103f628644a792910ade22dc8f8956d25ae26bc8f38a9483f7306405c80470ade297c1c18d11145d009649e806f003e0094039807505a2030400282bb0a7e26042b593cf079e484a0b8c1710e9e2a8a0b8c06f00e60b444c482bb000905be02b8051264e3b3a05cc5871831011e02b80510db25be2010c009002a008405c893d274605bc51c804682df165c4894047814605e4357805700aa01443f28913126a247c35a859508f61a6c4918421121e22b41a8887f056a29c2010c015001202e422f893d00a2015c4a78a3927aa0a3c1b186af008e008400f8179091246c44798935120e0f641eb891f173e3b0446489231fea240c0b8816f03f6233205cc0b9122624f424d891f00ae01440518549149a25144a786790ade162461645498d5e24d41ec85e50ade162449198f31e82243a24dc05700a61634b7d445f87221b6463089e68173163c60c4009801202e422f967300ae01442be8a1b0db2318451283871371117e05c80090d76005402b802500a201d408f917d22ea10042a48f670936117c1e591708a93002400a917d00ae45d4028811f01ba015485280531f7a00e40a283c10f823bdc8c4449b81ba126c42a88570f623704a5496b31fde063c75f445f887a46140d48ebe851f014408f805700a60a3a05cc009002a02e2147d9131f9102e6028811f00ae02e4b39828180e201bc03980752cd61b646308a25070e241a05cd17d089e45d2030c05500a617f2004c01500ae0144004856f08f2253cb6f8a1b00c228242ba8579051d01862b796df14360c7c3ab400980c20a0422f85490172002450c40b9802a1b7400a806108be15243548eed017265d44fb40b980e201bc03a807321f200941e7801508be1aec05c919b0b4665d454245a38786246a05cc051023e015c2278485264e02e48c84549802a65d4551445f80c201c4037807300ea59ac00a86a91dda117c497870511921b7448197e111fd117e1c8890686c7014408f805700aa42ac22790b0850300541404311889e18548584061802a015c02a8051006a018423c894f06c62842030c01500c20a06028805708bd01863a9801500c20a04188803f16ea15a42cc8347815a1c62140c06120fa286418f806100ae00d483e834713ee0e0c00a866f004a01d436f82811cce159c2a483cb24250a063528a5f276a28ba030c753002a018418f85a3063e015c01a8383050223a43c8802500ea159c1e5938f26ce46dc51d930b14f51526037801f01820a6c61740618ea601842cf4281a5ae4ae450840618706015c01a856f00e201bc012805100e601d41e5938f00c218b42a498bd0b42291428c966b12361c1c48792ad27c62842030ca7714da2c5c33f8707254d005603080150502170439a87870ade015c01a807100de01cc03a966b126a4b5c474879126ce22a4497954711fd1706140801500c2015c02885c117e6) (ReplayFast.packedGroup 6 0x1eeca6f8b1515de1f1c488867b0376319426980b10e25166634a98750ad609f40f981d91772613403b86bb070212bc5da859905c6455a269c13d09a60ecc7e689a92359148e58b87170e064704b18852285c72ed435d82f7222a04b42478487162e5574633427d97721a54c3a856b30da613403b86bb07021cb418482e309ca0b7417087170696090c142828b058602c405e81a304fa022c3d082f7114e167c5da994311da212c3c047a18f4205e22cfc3e50b3e49523d0c6bb095e1e845da859920920e549b080568f431c041f2896b0a2507b61c081ed0f420d2418547a18d2a61d40f683810352090c1454783a89e15042128aee8117022cc164781825a19ec0bc9399244a5f6c582476f8d7612bc0bc93991d9a2f6478c475795923474c5c474f962e33546788c4c8d5f0e043578afe8e9b07643a3c26916991d1624784250d3e5fbc064887e8e27044408d81ae8a4f5fbcafd89b6803719ec34e93d30aea123c4af801a81932254425867b088a1c4c362401b8ec2419ca4c80c9003506fe2cc91568193220442681550822149c0df85412fb603244374723b1721c4e05882b528a90de62ba817880ef0e0403b837902f11b860b88c1686f326b41bc46d98786225c4259481243a1102361d43511350de61bc984d166d0de61bc8b1d07021abc57d84bf16ae15d44af989f14de220447792d70d6b53f45a74379963a0de457d8b5712be0e0c96146af8ee65192354c15b2a851a9e27e84c914d6299417083eb04090f5e1b983d68cff0e4cb39466b806a1c6438d85012a1a48c41a591ec821f1a74087463b884a123c977462f8476097a316c1f10c19189e35b83932e5518963b9874c84131a9c104462382be11ea300c1d9153917f6bb1846b09a262ba2e8c0ad0b9b057c5e345bb8b7617442ea85cd0b45175e16a83548b83170458e803f015a24b22e0c9791602122434f932117720d0c5568ac5305622e49039803268e2b6a093c15528ed002600481268b73002447a41e5801207922d1c0090edd163e0048c368b1b00245b5458b80122eb2124c009049116260048d00877700241dd4109801204222c0c0091729068600481a08afb0024335455180122e4202cc00900b114ce00485328a930024510451f80122dda25bc0091a2909660048258859f002416742c380120b0a18ac009062912d600487468967002431d44a780124dea24dc009094d11ee0048dd488db002447b445f801228ca229c00925910f5e00491e8879f002487243bf8012463a1b1c009312d094e004825286b30024866435180124302188c00908d90be6004905e8593002417c42bf80123cfa159c0091e210a3e0048f0e85030024786427d80123ae2102c0091d3507ee0048dc883ab002473a41cb8012396a0dec0091c9105c60048e4082df002471d411f801238ba05cc009138d027600487228133002446a408b801237e203ac00911a100ce004803280e70024045406f98f243ca030cc7921ed015e02b91810b5a45ea02bc5a922ed014e029805680ab01547ea405380a6523c02a405798a2491202acf950b5a3f3a029cf7d291e3f52012c02515a601ec0bc877312f249acc088ac70ade2b24562851b158201469d2848f10f1009633c87350d6a1cbc03d817900a21dc41c180250e7a238c3ca92e5158e014c02a85712f2e2b24552843112162b145608cc11599015603d81790cf21ad439a80510ee20e4455f873d11ae48ac46e886111be212c1c180530ae216a42d58ac9158a1c1ca4a805506b2301c048809d088a2b0202ac2370476263c55286932eea2b32029c07b02f219e439e88e10f262b04562848f24310146569856f0b2a2b24560941b1589011e28f81bd0b610096397807b02f2009455282bb159e1a6c055848f1581009656786791582123c48288df109622544ea931d12165074210955480434044493900a803f1a7462740158cee64f2004c01f123e009402380210012015400a856f0b7e16e42c585851236248c4898945085247d473980b8802b0144004804700aa047c00f85a5002a015c02985150bb2172c7fc905727163f5a012c0470012009403080558bae17145b44025923e007e0048047003e00840128583008e002403780550b964772037c021004a011c94388e90f22246c225800900de01d42598783128a4a84487405580ae014c8ec998f237500964898055008e0084012856b013100960238009094a01cc0128055004202664a2891b3052248a039c0470012007e2e285bf0b72007a030d8db008d015602380150ace5f1c489404782f2018400480550042011c38586a1090601cc48d89230aea01c428c851b16d2247a039c0610012015401080470e5a1d4c241856f0b3a4b5c47787930b5e146448d8923121e02e44af40478ad2011a02ac00900aa24d2038d2290eb10156037805700aa01d431180350d6212da030c06100e21ab4004806f00ea1ae425b407180e601c4010875300aa014464b4073848601c4010807313a226044d798830d420f3a039c07100424dac039898d12a2312c4d34073846e01c4010866111d2481c039926f12a901ce3c888a880e30054a2440478012239cc3a86cf1ed10096004806f00ea0094c3a4015802a011c4918009002a02642df85b90b8a15bc0b6802100e201bc039807521b61ccc00f891f0b16244cb8588810172)) (q (ReplayFast.packedGroup 6 0x1dcc26869530ea15ac5dc80090256067c0c99731025206a400d808b28aa0b0c121828b03b207cc17f80ff037e33546648c930e8a31da0dfc69530ea00240d4838104860a2c0f981290036022c03b856b222a61345dc812b033e064cb9894550586076417f80ff0cf60ad4396869d0d8a22e445b8c63252a47c425d956d17aa627c5e840ff95de03fc5d48c3d18aa309c79d8c4481ff2bbc15a86bb095e19dc38480711dea0a6c149862118f61b1430188b70c5247c462b8ae532ee2eaa038c2e30a621c7a00dc2452f0900265dc869530ea15acc268077070251ac0049541041e0c2c0ec81f303ce006c038812d01fe06fc269808b263d06fe33d848f02c24854a40826911222f0c60291f132ed0586247869d162a109406487a481ff04b434e8ecb09a603fc58a8939190503fe247869d242a327cc7d8bc480e3006c1c08009060a0b4c18581f303b201dc34a98750ad62ee4a35984d01fe01c46648c9319aa32c476593a5091e3412038c0770d2a61d4c268bb907021aec2b5946b00120c2c0ec81f3060a0b4c00d80ff0cf6083c038848f03da2c5464485712946119425781be81ff15ac5778c390f862ebc4fc89fb18aa310cc6a851b0e2a17ac33b87090e5215c429197530f460ef44338889112248bc02385af1d8618a431a82c080370e04004830b03ce550403b86bb0d2a61d42b58bb9309a006c57780ff188631340458c2905ee058428c871e81ff006c577838100120c14169830b03e601dc34a98750ad651acc26869d15ee17ac38480ff174e30ec38798232ad903fe00d8aef309a0e0403b946b0012083c182830b03e62bdc16981d915821c2433b85eb0e4e1c3c3228be732ee23b447588ef112e231c3c98ec30c0e18a426a8cc5313a4b94611401b8702002418581f3041e01dc34a98750ad651acc26825501fe07e40bc827d162a2ef45ff84250716006a13ed84d0d2a61d42b5838128d60024107830b03e603fc0fc817904fa2e643e98bd084fb01dcc26869530ea15ac1c08009061607cc07f869d03f205e438798f9166507e603b80ff0d3a0e04004830b03ce07cc0ec820f2a821a54c3a856b28d661340fc8b17052252041c3889123e21d7ccbb808b0c8d07e62f5869d0cf6123c0fc8b15084a1e94425889509ba5f6cc5c8237291907e6247869d29020f0c44c8839109a22ec391844081ff2ee459080770d2a0e04c2698750ad62ee4004830b03b207cc0bc81e72a8203fc664948111322134c68808b18d903fe33d874c80130e0403b869530ea15ac5dc946b309a1cd4396833904fa07640f981e705e200240fc80ff06561c0c0b880bd03aa0ad41f48b171836330c5eb874f19aa0e145b2816d105606bc0dd83a487d32c844e4867b0e8d07560158027017a0752195c0770d3a1a54c3a856b309a0e043968703097605c426584cd017a075415a8179317222ec45c88b710724a548f8989f162a0d74a40997717a10a4634e8c15181a2e5c5b288ed2ad903fe03b869530ea15ac13e800903f207cc17881e7070251acc26872d15de1abc3938703097605c426584cd017a075407f8ba717d23114387832a81ff2bbc148870f0e162e3c5d28bab070e4b943b080ff17410a463938aef05222e945f3832b18790a4605e8575116623a494a87830a7a05b421082912d8507e6123885d02fe1602004d84d17721a54c3a856b1d1200220f6d8d504d2031428d8ca280e317ac58b8c1b17ae32acc4094810e121cac38a82d52ef9002613e81f303b20e0403b869530ea15ac5dc946b309a134c22e81ed0b5e2224443929523e200240fc869d00e24ac4c8286ed26a62f0a0fcc0090d2a01dcc2698750ad62ee41c0946b04fa07640f984d308ba07b42d78889252a222c44b859904fa07cc17881d9177261343968703097611949a98a0080131a5403b984d30ea15ac5dc838128d609f40ec81f309a611740f685af111622542cc872d025a0d2c62a80090cee64f462b41ed88ba1a5403b984d30da61d42b58bb907021aeca35827d03b207cc26985990e2e07b4396848f092e1254096834b13e227e44fd8c5517ba00247c28c570c523f4c85a8f7b078205140fc941e80130fa4358800905865152291c709273e136a22ec69500ee6134c3a856b17720e04a35827d03b207cc269852308b9134e58b87c30c2a19ec26984252aba1e02291c48f0e25117634a98750ad661345dc859d08b9134e6618cbb179e1c2430392d932ad119603b867b03ce61341c0872d0a462c5222ec59908961a54c3698750ad61c5c13e81f305e207b45dc984d00ee0e04396946b06961c0c5ee84d308ba309423286150b3e3de48eb8fd121660f043e088412c8246ca30acb170f421f0a232c5990d2a61b413e81ed070251ac0f982f10e5a1c0c03b984d30ea15ac1a584d308ba3094b29963117ba1c5c8ce91a51f7e4634853859f09da1854653445d88ca1174a2847a187861e8465d47c3825a31323d0c3c3084a1e0666a990d1949167e13e81f305e21cb4381963109760d2c1c0946b17ba16640f38bb9309a01dc389867b0b3e3db42918b150a360f0c64f459f97721c4cc26859f162a146c26c948f1f7d1c4e577812d0a3630e22cfc4bb00ee0e04396867b0a474d4c63292bd0162221c2d981bb0e26022a269d63109761cb45ee87171ee647047e68f43232e148c1e0810309b2) (q (ReplayFast.packedGroup 6 0x1340998d41007217bc6a28d75020a0e5e3c5809119fa0d1e0d18e1a845b0ca41968df51c0e0d1c6c684331a8a35d40af85ef0bda0e5c6ee8e2501f208b42ed91ed08f637347088e130f72348a219c3471b1a0cb470383291bea04cc6a0803900b617bc2f684e70a0a384402784331c1a0ffc1ef883b0f1e035470d85cf2ffd10ce20d83e9072e37721f4c22d01710ec62828e11009e016c0ff84052d3d0d1e1968e0706520c9e1cc8df4845f039c0728e131bba08b423d41ff8bde17b427385051c2210141ef4149843a3882099cce7182e13fcb3641159bea08a471040698732381a033c0e70761017e193832929fd016e2f885ed00ce016c6c6814d02a6051c6a08df51ab6017c18683291b8e53640ff405f80b636340a38d5b029a35040a98df502aa385c0a18ce70265016e08a805b064a356c0a281871a81016e08a805b1bea053c0a48d412872356a02dcd7507d235040a28d5b02a2385c082805f00b6019c0a185f10bde01a445187f10f12025c691822f068e371a034ce2100d2019c210c5ed0bd618e20ffc5f10bd607fa08ac1151c2e054421041ff85fe07fa08ac1151ab60514210cd4107d3067c70d43d981220e960cd8cfc8703025c1bcc1871ae907fe0f08daa822b0c3402f805b00ce17c42f785ed03fe348c1bc8101022a04346ba8d41012e053c3c58df50fe60ca41008dc686f3339c1bc41ff99ce03b40ff8379934656120ffc06900ce050c2f885ef0bda00bc0138137021a034c6a0844b029e37d41948dc703fe1fe442283dd1c22105c69943478be217b40ff422f81da08bc194952723da0bac5ae861e866f1b4c79e4331b29a44da195c34319a10c2e4bd8c1707290bde2649579138a144a12bc4230d3e19ec4258853112a19542228cb504ae26da171d69902aa051c96542c185be163a001c0e7089a000a148c10717d90a2e268803284730e1c11d98368137026c11c98f484fb51f40b6861083ab00fc3bf8346819303241bd803f1639032600480c904fa075458b8b1507220dec1b492bf02da15bc577867b084a123c2a0887f109610fc1dc93c9163109f60648b19162a2c845dd8b1715de07e6212863b0f4907563bb929e8193600c5908b150192075431481f911da2254577869d091e60ac55641f98aea4ac40f941d58aea075445c88b7252a47c445986ed313e2bba0f9cb1b014e2b120ead54915dd03265dd8b1681870de44178cbe80ef01dc3b98ae901922b8403b877903aa032406181f315ba2b9c9728ae50d3607e456f848f15b61c1c6e7969b15c650d455341f98ade2b74bc786a683e72f945738ad90d3e2b6c38387412d360ee46b7941d154d030e06481f301862f942578e590d0a1c945738ad908461a7c56d92a111be212c42988950caa489465a82573171030e06481f317ca2b9c03b876703f2164c35b8ad915be1a7cccb8851117232d4c5c982b01860ad4a298aa683f3075456e41f383aa07cc2cb8adc83e7075456e8ae725ca2b9434d848f15ba1a14a3880ab11be0aec44a8aa7327a2b8c361941c83db1324c3185b883ab075403b81ed0ef22b9c6778ada83db07543c680770ef22b9c0ea84e70d6e1cbc0518adb15be2b64383851b282660d42188ae307064ba455392b506721c7a0eac17901931dec03b40878b7a07b203bc6b70ed615bc03b8595010e2b7c571893115b5021e03b9633077e032438c40778d6e1cbc03b8ae5010e603c0ea871b27d24f6c9f292f90fee183a0eac6b7010e5564c07817915ba2b64571992315b5021e35b876b00ee2b942b7808703a907b62db83ba83ab2b7c5748161a8362b6a043c76b31b6021a064c0a315cd021e373859a80ef1adc3b580c900ee15bc04340ff8e0e2b6a03bcae90d6e01dc06480ff32ea5d0c5f284af02c206fe348986c82c31c64bfd8d6f233503fe3b5859b0ad6612460480a30e31032603b86b7301e2b72043cadb28362b7a03bc6b700ee1dac56c8087011755640bc408789ce184c3eb856f0b362b7c1ec8adb28362ba42b591b680ef2b642d284e7090a01dc38c8087262614e203bc4e70c261f5c8d883d915b101c635197b3046e116a00dd2bb1d11002634a838100ee61d4c26856b177200240d4819f0252006c038816101922bbc1a180ff18aa310c33b808b189a1aec2578c2905ee3cdc29340ff80e21cb403b869530ea15ac5dc8c17068603241c082dd001206a400d8193309a0954096817103aa357c219834305ba0cc428489c10edd03260388bb90702058407f800902421cb459080c9169905860f9945681ff01dc34e87270cf601c434a838130ea00240d4801b0ad6613439680ff162a2c5c212848f27a61e9444a86c5056a278c0ea82370de61b8464140ff80e21cb460b84bb01fe01dc34e867b0d2a0e04c3a80090352006c0c99731025215acc26808b28aa445415a86c5117222dc44a929523e2058465d833718dd0586c4f8c0f18d20e1c62f40ff80e2002409083810e5a03261e1870928ae305c0ec84bb2b3d01c634a838130ea00240d4801b03265cc4094819f02562ee42b5984d00ee1cb4121808b28aa0a2c15a82c303b207cc17f80ff0cf606fc064869d02c2520403888392fd905860b08b168193076412181210d760bdc0f68b1519223174212869f0ae6032443f93530976318a0f6d4810db22264431884d1a62126463641bf8702) (ReplayFast.packedGroup 6 0x4ce01d8d5b01ce17bc2f684e705ae393c70885ab0a02387a080c5ef0bd6011420383c7087a33f470d810103463632080ce2101ce17bc2f58045080e0f1c21e8cfd007a0ee401d8d5b0096016c2f696b7043a089c1118dc71bba081c6d540f98cb6389207ac1931ae902e6709843d00db33f40d48e1a808b04040228d8d10621f1c01d8d5b0172385c09e8d4102ca01b407280e7045e03e46ee8e131b8e35d402c8d351be901b601e88250076356c025805b00da03d408bc1331bb903d601d8d5b0096016c412803d00da085405c8e17027a35040b2883308f6384c07a8d231c4218ac09c40f58172385c09e8d4102ca20d43d48831107600f409f8e11022e03d439f8cfc827f17bc2f6844f07b904f641287c500760f046ad4139852a371a099c2271c4102e60228d8d104a1f1401d8d5b0172350408184d92e350456276866281f3037c0c78cfc817300f441880451b1a02e46ba80f38326386a05cc7c70076356c02585f10bde2334083816309da1e2470f8e11012e024469196a319f90116418803d017203cc70b84d9008a3502079c101104a20c401e803b1ab6012c02d85f10bde045406a80f901da03cc0368ddd1a4633f4112821f011e37d46d5878905fe040c6a04115822a384c0b48101106220ec01e803b1ab6045c708965f1c1e387a08bc825106e00ec6ad804b00b617b42f591ed042a01b423f8e20822b05a441b8101115617b42f580fb083a01cc10a84648203102c71040e99b8e37d410b8daa817320943e2803b1ab602e4a788d40817320c401e80458076356c02585f10bde066c0c38cfd1aea024408387888077045405c8115008a0c946ba81050076383402d85ed2926139c074883d0cc638442828e1709b2542422d40e9822a01141928d75020a00ec706803d0be217bc419845b1c2e1414708804f072d01166c6803b1c1a045402d85ed287201140748e172c3e50ac4e7850509ce387c70883ff0d8e05e441d81b30fb6172c0338e1281d3011408a94391a8200ec706805b081213640998833104a21bc3e285252ca2139c09e4045822a50e46a0803b1c1a17b40228e17081216a426c81331c3e20c4412883b0f8a5944b8d8d7502024acc0a084e70d8e3842022c11519ce1f3a01dc115008a384c08b803b1b1a16b42d58e17139e387a01dce21022a524c273815b022e50e46a08039007637740228e1301d217bc2f685eb044e103c35f83b10c6e385c45185a71076387c1ef835f1c21045e0228e13007637742f685eb022e223c7108227081e1afc31b41179c4221cc08a81172926139ca1c8d41007200ec6ee80451c2603a402d8227081e0ec42948e16822f00ec6ee8ce71b1a0e6c1ce8e0712ca37d2034d6871c21011608a80451c2e1064a7687a6808b106401d8ddd02923634022811702ba01a208bc115287201cc97b80f7035d01a61ce8df4808b085404280810292363420c803b1bba04542f885ef25ee04e409f94391aea009c080811709ce350402280391bea37c47108dc70822013403489151a46025c3c44149883200ec6ee811500b617c42f7815b1d7a0c9407d82151aea524ca10943909ce009c08081171a8200e40228df51be238846e38411009a01a469180db012e483a034c5f1051a2e7470840459c42009c2738ce70bde17b420883c9114620ec1ef83611c2100ee01d8419009237d40228d8d1d7a08541188e211b5601a470b83c9114a1f9c0f040b9a8723502034c15b022a339c0348bdc808b00ec0248df5022a011405a8d410172385c311933d042a08c46ba833f1b5502e601d8049037602e470d413da56635d205cc519077611443904045807601246fa80691c2e01142d284511c4901a63118215046238840ff8daa809308d4100404589ce011424a805b0a51011643a88ab086500ee05c803b0092139c6c68e131c2e16b420680e71c2e01146c6404980d2348c0248115016a350401c80b91b1a384c01d8e170b5a039c0a48df500b6547cb6b8e2080d302e46c681491bea0a64034403b817236340a48df51c26106c710815f01ce045402d85f10bde08a4207803b1b5608c40398f9701ea348c67e8049006e546404783b10f12040409e403b8452045401d83b1267a02d46ba8d41067f0d3c0f040b98bda17ac19f8e17083602e41f482311b8e54546d541ff807617b42f581ff076211fc421433f81f2056c0a48df51c2617c42f6833f278601cc6e382151c420f24a7988a2867f10340ad81150bde17b42098e211c220f24451883b07be139c09f4149822a339c4b54115867e371c0a481148403106407e86f6822b045470b8201092b10447104201861a17c42f6833f1b8e08042f587f9110a119631c8e2088b7102409941e18be217ac0f044339c420f262f685eb0452104431c433f865237d408a8e17061a016c2f685eb1c4208a42088639045b221440b833e826717bc2f584d907910456099822d1b8e0ca408a422d829204ce22d8433061a17c42f6822d1b8e08043f8804d026611ac6c68d410072057c02d9763005e06ccb4a8e0d08ba384c07384070f1d117620e94ee88b710cc18685f10bda08b46e382010ff2211409985ef09ce140c2828e1f1c225abc1f18e130896115469194cb19d206ba219c30d0be217b41168dc704021fe4422843303fe3882220d6e31a4510ce18685f10bda08b46e382010fe6))))) (q (q (q (ReplayFast.packedGroup 6 0x5a620a1c503028304e4390413fa22e3d8c01c916101fa45b4114879b28ee22acc0e9809262217ec35d863c827b065c8b341399c522712099c0e701be03648ad8eb72b763c2202dc40d00b6538c8ad4117882245b208ac1070096039ca8d40f981f612e407a8eb7006e119c8a8846922d613c40258e29020e04c43e680f9222e1b4c00280e10227232c8b640f9813a45b400282270fd103d6a5c80f90cae1a4ca6584691dae452c07a902d0203068c8b340f581f2532c07a8005013e494483a821f29721a3c075846922d617fc8a88005073a445c08081790ed216a48b04101800a03942d284a11a26050c0a3814d1be23edc7b18d3d058903e6a5c82431c521fea07ad4b904aa027c0758e2904e609ac13d907508c20b1c14a916d0d0617fc84e914b22a207240ef94d72a4103ce71480e701ca03648ad90d91e1252e4135827b0ff503a6816911702a600e43cc87bd02be0f047db40dda22e08a48b640b9817216fc8ad840f22d902e60b585390a024544202916c812f067c8b3408f8f56456c75b80e3013a1c6420d914b087a59fc036cfed00d306348b3405b880610248a883ab229501162e9916680773cb4a724017802e016c70b80970076356c05c8d410206011470685a512b21f44b4381150806384200bc03b1ab602e46a0810300b6385c04b89590f92011470685ed002e112c0ed8068802f17bc2f8803b1ab602e46a0810300da012c3c580451c1a005c20c927919fa023c220405b81e602e46a0801701f2363406e8cfd01be03a4708803b1ab6016c2d285bf0382387c3ed84f104dd03ce00b80f501e625bc69140f981ea596c00b40f5802e03cc69180e91c2200ec6ad80b91a8217bc2f6844b08d2387c27883e3108a1f4445f40f38bde17c401d8d5b01723504081806d0096037467e808f027103a600b80452dce383206ec0b91a8200ec6ad80dd108a1f4445f8017008a3834b08802b08320f4cb7986932d0e38446c2803b1ab6339c2788e1f0b7e055c136860c81bb011470680172d0e384471084050076356c2f785ed07be0f74278844b1c3e16fc93c40b9808a383400b84190172059406e8cfd01ee0f4c03994352c8d037606e80451c1a3884202806881bb0374036803b1ab6012c02d80f30fe203a46ee80e10f3622ac71080dd084103a605c8165008a383400b84190076356c2f6805901fa11ec9e1823101d103ce06e85ed0bd6228c23240dd8172059400b821508f6045a05cc017008a383401d8d5b1c2e025c70d96e71c22100c05c819f108a36343e888cd01e9025e2738017008a383401d8d5b09d613b470f8d091c21005e00b806d807200dc0368d40802f384c09e8d8d01ce0114706803b1ab6016c2f780171c3e16ac0e087db1076084c034401781f2385c00b85b71c35005e04b8017027a363407c8e171c26386c71281930a96350406e8e070e2e0c9a06ec03b1ab61d9c6d8859d08e6139c0808e10812f005c709803b1ab6348c0798d41020603740478cfd032e386a00bce130076356c6ba8107002e348c04b80dc802f35d400b809119fa04fc3de87d5027a363401d8d5b1c26011470680f91c2e106c32686e50de2386c0d496871a823844b2884010202136c09984f110be387c95e922b0b6e14f474c81131bea0e64be9413f827a363401d8d5b020e384c07380f91c2e0114706804b00b61f743e495c71a4e139c0338e1f2c2a38947088717080237d419d8798802f04f46c6803b1ab6041c02585f10bde1e2c00b87dd0f921f64693813d1b1a00ec6ad81071c26016c32686f10c9e019c0b9817525be208c29e413d808a383407c8e170836384c01d8d5b0096016c2f885ef02d204f46ba8107068e33f401b80e301221e2c09f8d2301da01cc10a8799080201a209fc03b1ab6041c06e413d808a383407c8e17083600ec6ad813d09ce487c2e18e1f09e201a209ec03b1ab6011470681871a82384c03481018bde17b43f140f981f23634709813d1a8200ec6ad8101020e0de2080ce1301f2363409e8d41027e348c0808141030e0f646ba41018076356c27581011c3d050601d8d5b009617c42f789590f9205043c5413f9c2603e46c6813d1a8204fc06e8141806e0e9206ec0dd008a383401d8d5b0096016c2f885ef0f1605043e4844b089e04c470884e727c904fe09e83811a8104f60228e0d0076356c0258039020604f470f813f09ce13b40808e111a464f9406e844b0282023c04b8cfd031235d20a0c5f10bde4eba09fc13d1c3e00ec6ad81030072103402585f10bde17b445f82d70f9238443c58e1b034633f404780911a4626fc6ba413d80761fac6ad411580b62f6a080c0451c1a00ec6ad84e709da585470840f99c2616b4073840d008a383401d8d5b00b607043ed883b00d202e62f785ed09da0f7a022c5ef0bd6011407c8e170812116c1e38d41017203e470b80451c36116c6a0803b1ab617b40c98d75020e067c08a8e110776040208ad62d10160452080c101008a03e470b845b1a8217bc70d803b1ab6064c6ba8107007a012c2f888db1e6a348c67e809702731e2c7264101808a03e470b845b1a82386c0cf8d8d0076356c0c98d75020e17b422581db1c22236c2318d231c3e13acabf40f98202384c20e80f91b1a05a407d85d92dde14e470d803f031a094207cc0f91bea1c5c71240f98202384c1ce80f91bb9) (ReplayFast.packedGroup 6 0x19e20e85391d3245b488b902d00da00f47b180031f6e012c11480b501d2452c2028066812f459c0cb8eb722d6063404b91512dce452c0cb8eb7205a037c20e845d1d3245b405ad117007a3d8c0018fb70096102c11480e8812f40b406f80031f6e107401e8f630206051401c84f12b8e1f3474c8113222d019e684915080cb03e4258403d812e00f2022cd09229500f638c8045007a16dc8b3403d82ca000c7db902d028e00f48b3819303523fb475b80df1532070427387dd11f611746e0914b14fe456a01ed167205a01b40b2804500063edc0a3819304e23fb48a880650a7223ec22e83fd2296456c8b6803d025e41d417f911704520e741cc811521b2451418b82932139019681680031f6e064c7f68107008a059413891510a3215bc0a384e7119a1f243e681a91b821f544208eb70122264caf994cf02e61a2429d823b0ada48dcbfd914b19d6198c53f89b531dd011681680031f6e45ac02285a50b5616a48ad916722c210740c981650a723fb427394bb1e1203c43b4803f04a10116022817880bf14cc28b84cb03ca05c2022c04522d6000c7db84f122a20194816814700da07043f0804b00be5a640018fb7009645b4114895b222e0bfc83a4065807a00dc8a58eb72dce06a42f1405fa2da102c207914b2dce456a022c0031f6e40b40368e4f0089016e18b914518624272022cfed0326459a008c06d2059000e0018045205a00448b5805b0b5616a48ad916722c2057c22e405ba8c24584022902d00da66fc0018045205a02d499e8f6306ce3fb2001ce2900ce000c8a8850b00b6017cc0e87ef0e39017e008916b008a40b403391610b52017c58b405b8266000e022902d00ce45840aa801122d616a4273805b080614a4436883b19d60f6c8a583a700ca139c02d806722c2100c022902d02aa00448b585a90a5221b441d83e110e6216c0738003093a18c48b6406d81be03cc75b406780be0114816801122d6019c2d5915b083a14148a884e700b638a44fa806d2c3e1e9c7f6802f2c2245b48a58405035e0ea406380f31a723c22036ce291345019e0bc805f808a40b40368f63029a004402f85e50a0a45448ad84e700b60114816801122d6019c3ed883b2d620404b3e406d80be004402280fd0bc9017e02280110b16172c8b3405b827e0114816813b00be016c06984e700da169400891610bc20424255955f2296607420487ae827f016c09d80d300da112c008916b0a0a172c8a884551e12532c67481b68277034c0368045002245ac8ad85e5089a14148a840d380da112c022801122d604ecbb180d3005e456cb38844d22a104ee2f081090ace1df415840d380b60114036846b0b9606ca036c06d00b6112c022902d002245ac0bc85ab0b52456c8b0841d2b4a11ac0d7406d808a40b4008916b00da45842d4817880db112c008916b0a0a4544226845522b625bc7844065ac22456a02fc0df01b23adc07a8f0880b70114816801122d638a402d85a913ea458202dce292cda112c008916b00b6456c0328f0908aa4544285805e80cb0564022902d01e2532c67480d31d6e06d401580df2c2205e48a585cb02124584140820902aa0854b698d1322a1016eb368045002245ac241844d22a214142f28178808b025c03280450022016c03691611ec60544273915b081a45ac2d3852910de1ef41324045808a1aa209cd81d1b0a106498884b12d0e0b32099d68722a1019603281178b9e459a080d14b074e5a52032c0651c521f3a034c1a31d6d0196032810100b613fc28291511d6e01a47f680fd1ec605e420080911c522e1c01b911701ba053c18d967b1e1104066d3915a81fb38a44fa405b82b638a45e34011802204e488b805b1fda05042e18503101e3d8c0a7938d22a2013cb25915b01ba03f40328eb681fb09e4996914a80fb5a1cc0e405f982e50e202ec1011d6d016e03480108093452cc0e8972802340b409981430022016c8b09381022e0174cc494a71fda451402495bb03d101260aa95911e120e6c86c8235009203f437b914b22da105401e960f0f6a01f467c909d04460ca4612907480bb01747f69117205a00442d2805b2702458408b8155028604ccb368f63035e56ecac8839d21b204fc28d916d045238f202ec01122ce16940a192b30a9623242ce405bac9a016c4079629004e04e488b902d1c5206bca65970508e20e745df90d880b759347f68143205a3c2402d915102ba3d8c0a6810500ba529c8a2839b21b201648ad96a70f6a1efc091405da05a016c8a8815d1ec6053401c964d1fda3c24ac8815f028604cc88b832f228a04ec4e7802f065a4274b4a821b2296592c1ff915b1b2a1e3a02dc15f002216940a191288023050c816815722a20044cc48fed00b6058c78489b1029a3d8c02f80b480b740b40a1801133123fb40ab915122c205545348473299607a2008c15722a2050c8168133222e054c0b4916100b605d423996151952532cb36914b303a456c75b814900ba00420bac15722a205a48b0805b205a050c09995912cda05220b4d02d222e054c0ab9151028659347f68a6902c7105cb0e802f2c51055e0ab964d1fda05747b1902d029a00e409981c10fb61f843d8964b22b645b4b538a831dee089c784909d052a43620aec1432cd9055e0a1966d22c2100c816804f026604e40a4c0dd22c23d8c01c902d02aa)) (q (ReplayFast.packedGroup 6 0x17b4350870b06a6195209cc8dd11d64fda099c85f10c247c446e93f68263103414840a9849e02a415382ae825f0b9cc3341258a860f4a08bc2a92e0a0aaa08ac5bb0f0d044e0c9817f0b12096207ec0fd04b1033613380cc8213153c2b640fd830615b204cc235059603f404c811e80af015c818902f2069041ecc98b56820719645ac40cda37e3d247e591ab019a3dc2080c3fb30ad03f63c280dd095a12ac25b40fb89561e1416785370e4103e620f84a681eb14d416740f38a6a1e14076c6df095a12da04ec5350f0a027438d40e9a0fa039e2e781a10b6e5b7c2e585190f0a0c7c073856701d2333464d8c5b197212fc9a993b910fa338c434866d2e2e31fc6768ce481d3159c07385cf0342172c28c8785063e2cb457e8b1f16721c348fc93b910fa2d2c434866d2e2e4c6c93640e78b9e068418f80e70ace1962073c5cf034216dcb6f8b5881bb179c04385e481b31c3426293f311ae1cf431f864327a5035e2a3807481ab669c2f3817881a70b5461940cb8e620bda063c72b1d2102ee39881ec8037006c4e040b58062079204bc38b1415023e2e280ba80bb1c3c02e408d941a1b3203ec22b184901b637d864a80d71a04134406985da2662033c2831d3d01961418de680bb0e2c18e405b8e620c52024c17f006501160d78925037100f68a0913d22763d6c89c913702a20cc41d49594807715d4cb140118daa4b6a001c03b002200ec06a805b22c2000c7db8045103a13b48a880491e125864b51803c809300ec06b805c807b00ec01e8e291d6e06dc07180e10b7a456c19b90d8808b00ec06a805b00063edc01e8f63028a53748b3981d031a068c7f68eb701c6035c8ad8f090ba61064032403b80b645840018fb7007a3d8c081804500763c24024915b2702459c033851b031a068c7f68eb712b21f243e68dc10f6e260c242967880cf000c7db803d1ec6040c0a2812500b645840018fb70092456c206803d1ec6051401c804b0f824b3406e80031f6e012c01e8f630072051402d91610092456c20687c1259a01148b39381011e0014113916c809300ec02285a500b645840018fb7007a3d8c035806922a2012401d8f09008a16940018fb7007a3d8c081806d00fa40b4b8d87bb1e6a019a03ec0450b4a01240349151082a5962034c04900763c2402285a500b645840018fb7007a3d8c20184ed129a45ac034806d8906016c8b0803d1ec6607426c841924f2459c25891c501f648dc49281ae809300ec784805b22c2000c7db803d1ec6112c024806d22a213b4065406d807601142d2805b22c2000c7db803d1ec6118c035d16b103a16a481680fb02725372024c04500b6458401e8f63000601247db403b80b64584022803b22d6169c8ad80f10b5240b4001881d1f6e00f47b18103028a00e402589590f921f343de806b259a01b4c0e812480db106404b406b80b645840018fb7007a3d8c08181450a42049201dc04500b6458401e8f6300063edc01d80498a3a1484a6e403b808a016c035915100da456c9c09167031a03b47f680490896068c75b807d0076011402d9161007a3d8c0018fb7012e040c0a28039009659141e583a70511012602d803d30a6532c015808d1d6e012403e83ca812f085406e816700e501f607680450b4a6522036c05b22c2000c7db84ed01e211a42d2805b007a3d8c0018fb729ba39ecc0e406b808a169402d847300da01ac9c0406d808a1694b5189bf1d6e3fb403684152dc901b68ad96870077016c0018fb7007a3d8c0a2914b303a10f401d406b81e21054258404580b645840359151080600f47b1804500063edc08189a080d7016c01e804500fa01a60018fb7007a53747b1404580b645840018fb7007a3d8c08181450096139c40e84ed22a201a409287c100d6590cb09804522b501ae0018fb7007a3d8c081814500d204943e2887700b64584035852a80d3016c8b080031f6e13b48a8803d00f9016e0018fb7007a3d8c0a2805b0b4a01a4816806d1a3501a608b805a80cf187475b405b80ce456c0018fb7007a3d8c0a2804b00b602241fe841b082e452c8b69167012e58041868069016a06347f681a31d6e09e4111821d20ea309484e40b580ce40b4186916d22a2452c8ad80031f6e00f47b181450072012c05a909d184a41d4111812f1bc502d60a280391a2e18aa04bc0031f6e00f4a488f62811f068c047406981ce038c034902c80b7000c7db803d1ec6016c90f84e7291d016e8b3805b1fda019c8ad902d01ce000c7db803d1ec6065c75b80970a9602d4197937d228a0a6478480c70b36112cb3c87b50f7e0f02063c0031f6e00f47b18103028a139c280813122a21f3405cc4010df102d6033915b00063edc01e8f630206051401c804b02d63a6405c827109ce45b48a881310f9a4b3437c8215044e3c247cb90d8812f019c8ad916b0b5605e202dc03d02da06bc816803d1ec6019c8ad80e700063edc08181450072016c27381311c9e1f342d587b722d614048a896a715063c2410a80eb0a65016e01e8f6300063edc74c97cd00063edc81691170732016a033c03d1ec610740338fed012e06ec0d795a5089603d478480d9295234ac3da40979b4e40b2033c06709ce000c7db803d1ec6040c0a281310f9a21043db841d027a3adc54b8f092dfe236c4b79151089633ac7aa914a80cf025c03380fb1c1d) (q (ReplayFast.packedGroup 6 0x139c096801503f637b406441fb89ce04b4020870d0af20054cad88eb11d2218494a93a503fe331a0f4c1590e1a15e40fd8201320a1d7496b81e88403139c00a88eb11d2218494a837f007e04b40f293a503fd07ee0ac870d0af2139c1c3875d11d24a540fd84c526a604b20fdc90103f61c342bc83870eba23ac43084e7002a331c09681ffa7622c520fdc4e7002a2c546f6812c83db15e4262842526a6643444093d30ec21a840f4cae511f235b20f2c009156a024c60e41e1a1a20e6c81241c980122d9c0e441dfa30e41641cd800480e709fc0398399073a432a0afc72b0d3e08ec0af41c9a462080a08cc3852275038e8e3876722f103565b780d516c612245b640b38a9a117a00ac0150ee6616200bc23b0e561a7c24482bb305619f445c88c1240e2004c218795116a0d54bab8423084e10ac1d182db05b255d44c9401586fe15a45b3817901c600fc3a8865d002a156c264801716222bfc5908d91165d005e5b38267095e2f848e3401581c615a45b387510cba5b1c0b686750cae00fc13396cf19f60024059856f0b4229ac169801731361d7c47688e9112a481c08c8aab15522ae455a8977002a2ada08cd82b116a2b9a00bcb11157a2bac5ab8aff0476005c1ad40b38166072408c40b387061dcc2b480b283930dec0e441db8ee64c5a0e4ccfb0ad2189408c41b780ee2b5a08cc11901c62d9c2d081a991fa4d8208cc1190706038c67d81a926c215a415f87510052082c12586572eb506a61c182e8830b03cc3b8416988de2b4208cc72d01c60e0c5b382e906f64d840b48179030a0e1c56c857b3082132408c94fd15ba07dc44f8ae4830b2d9c0bc872d07060ba41bd936101c605a459098411622132408c94fd165e07dc5a985770a3621ac93841698ce2199421b843530c20d6474984d10e05054ea9d936081af10c406b40e38ad2038a087ceb30b523a5a063c4bd0e12031a071c0e3021e48345b3817919f605a4c3a868d15b62b9c5758ded15b9043e67d920d021e038c0a9987482b32d9c0bc415396ce05e4346800915722af45548da11bda0592087c0e316ea48345b3810f02b229040a981790e562c8456a8b4d165e2bfc25e851b05aa1c543fe410fa41a043a0a9c00906fe37a2087c00916ce2d5c0838a4106fe05d46f48ad081c71dccc0840b78b26252204ac2bb0cfa1a7411d889d021e10eca6495572ae6025431a839f0f5a0e8a049c2bb0cfa1a74049838704762274087963508765324aab83a3073e22dc04a80df02a660ac01b80b713d64cea049c09330022b8a049c0930d3a2b34ba5838911da23a444a92953056038c5b3869d091e305458b8cfb19763b9cbbf8ca502da0be2071cb67025a2fac6228aef130e0b7c2c78c3c812706a40db82bb0cfa1a745f18093159a038c0c2957d04be103c11181c9256a4a9c37e863902a608b20e4c38315c60d0c615897e81c71c1c58c4093857619f434e87271a420ae4ba5870f07120cf447688eb27d6201444a880d0dca1ba412e9757305662d407189bb01262054a8341b784760dcc57141a996961d4c004837b156a066c57141a38d365b442c8419b95ee10ec5a6418991de66620bbc3ed0c3d05d61c59713241222320b9c6292516224c00a416f8e4e47c4a1387a282d304b45f7416786262c720b2cb1d15b610ec55641638d421a74c438c9482bf642cc2188b882bb09043bd8b2082b70aec34e88ed11e222543ca982b2fc634ba0acc43b0259055eba393e9041a3f1a0a8c2dd25d6479c10882770231053e59c8cd916b105260168027023601d206dd7ef01b5050e1be8002828323f4093412b891600ca093d2f1063e159c2c2920d02ee0c94b0f861725ed01ce13f910d073642f201cc07307fa00e2089c2ef0e05044635d85a281fb1acc9f4862107ce0834019406180c24042079c6b726c1039e00d8b3481bb23f45e340d7988e254c06b40d5891e2dc205acc130ae62fda04cc4370065023635c808c8113051401c408180321b7c16f94092fe60204044818303260b7c09380190596047c5d9408982560262040c2df27760b7ca0495870032022406e8081124a0352040c0190102022604482df060a05ac04cc3f5059d022616f83052b0e006404480b50132039c2f14099810e026205ac2df061205fc05a8273037102d616f95870e66042438140898032037470480818fca03740bc405f9e8a401410c85a92135006600c8059869604aca11401980b2093400c83490e421de4c8094230112020405a82df24b20db4011811280b300fc00c82df0e660a0402c816f037a29ac0fd8703004615b426580f300be0c14184946b2f0203f428396ff1d1e00d41b240fd8a2a1054b75807280bf1ccc0bf871f0e32147c02f40f38daa1c6202cc0592dbe0a0401f801905be550c07e940880bf10e41e6405985020b7c399805f00e6128c02c405f85be1ccc25480598b36072c381401985be017c182830902d6016411980190e2e66b430598a280bf059420e82df0e661c0c08889f50282602c356824d130e21740c7817f032603cc4698c81063e162402f80f109520ab44e081cf1da63c8475a8bd882831b5423640f3883a5d7429c83cd01e61c6a093c235104100e602580391515036e33c84290d3e15cc3608489136e63cc22c84570b5e16cc11380db080a049a09fc779302104f628c99008277) (ReplayFast.packedGroup 6 0x6d40dc811d0fdd015605c952d1ead01060008b3916762b7c1c68ac8807f41ac865825b1d5d00ee252877b0db900560008b588013020c1fb40018012005400089011571005600a80010081005601d8b670e960004004801515621aec01f803b000200245b3872900aa58cc9d184af01aa15bc72f8aa91556095cbbb40558ee600ea01fc03f00120004557403b800200ec020c009155900ee0008009002a2ac401d800100122d9c0bc8aa912be0e1c4389801154d00ee000800915790006000803b1642000401f8b1300022d9c2e08b16807700fc00080410076015400a8b15070e018497388f112ad01861c3823b002a2c541aa86f513d22bba02ac015019230040ea8bf880a708ec1c389e912ae1bd4a5f4041800200ec34e8015162a2bbc212848f037e1e9201dc00116ce2c5a00fcfd90f3a0152000c901000207ec15d80010082005456f80010082014c01f801f00760184037403b802a2bc45f389790476310c4cd869d2c6a02543ff81ed1879007e000804100a6005401d801f13ba277c5f38c23002e01844cd403b802a1a7c582401f802a262c00f8bf1087660ac63688b90ee663a42fb401f802a262c33e8069047601dc60989b7007622dc00f91f10e1617a41ae40698846005433e8069136e22e445b91f100de304c393803b0eb21bac458406f887607a2034c0770ee650a41c184230cfa057a029c01516ce30ec6068cbf08761d2c6614041b00600040209801007e00540f4805315e231045d2974b11da0be40948069112a05fc61e81572ad630fa029c03f0002600402081e9002a2d9c0298c9d197e2f3cba588ed05f204a4034889502fe024c0ab956b1979014e0009801008207a400a8b37002a1a7415d87568003014cc00800080a7056403c800100de00fc05a8b2f00de00040ac80b500f2109425f837f025a08ec02988070a7a21fc402890128ae076454e86b480a7014c4808b56825b00040378159016a01e457540538576014a05ac4bf0e5a257c2ba989f07060e1c4408151031101e67b5800080d70aec11d81a2800301bc0ac868902c601ac00080b512022d5c15d8b5300a7123c34484250e521a6c03181a30d8a08dc11d88b9252a2124bbf97ef088a10fc0b680b10772014c1ba943680a71cb460f8bf72ff2122c4a981eb02e216e2000c06b02b201bc21284bf007e1dcc3ba986d0cae1a443b5856f0a7a24c443f8883159a22549738001195a32bc34d882c80031dcc5b3986d0cae1dac3b6877512f212bc096856f0ee6239c526803f2916234c000819300a501ae03c980300f20b7c1ba806f0d1205640b180b503b606f40b6977f10fa21845a6806b1a62076409084e4816b00fc597407991f201bc344815902c600fc0e4807918162f3465b823b268e207c0ff86bd196101e60378159039223e43448163002a076c03c8c1f0336338203cc079016a4b9463e40b5878601e43448425091e4ccc21f884725ca48ac05a9347176d076e34898868393109425f877330da4fec348856f0a7a24c44418acd25ce04b20b1c03f02c6076c25f989f110223bc43f884b0aea257c0e489011dfd072647c81c883b712fcc4f888111de15d499992b11599072621281c907122f220e4c3830ea62d9c9728351114e10fc1c383c303c9058e25f989f110223bc2ba869103f261b496b877f310e2d3a096d34700ed04a6348831080df2d9c096806f17d20dfc4808c4902c62e9c9a392e711e25d2c094416384762d9ca2b834303b24c8454e8c4d0ffe0e1c34e875a80df018457f812d12020dfc0b1895711d2481c0378ad7268e2b02037d45703b201ba0b1c38715ad01be2ba84bf0ec2255c44088ed0a7a20143298a9d15f501863b981628043008403085a900dd04b61bd803f15e20564c0182c115fd04a63a58c4c807f00fc3b98159025a04a4100803f03be0dfc6c5851b00120724028853f03b6267c0028349053263dc78f83f91da1014628d857100a107261bf92370a3615c40e48afa83bf0dfc6c584e701462bec273837f0ee648dc051851b0ae207269dc8b48807f0dfc0ac812d025208042b884e7002a2d9c10392312a1a00fc0e48bdf03be487c20d93c903ea1c5cc3686570cba1674bea8f1718fa3164c918ce083eb0dfc004801516ce07d40cf8a9283bf0804273820706fe00fc0e48159025a04a428d8571041200545b3859d190a1c5c1a1839503bd08265b3837f246200fc5ef81c9002a16746428717246e522c78b816d1dd5081e2738159025a04a42b882010a360dfc00a8b670b3a457a100c159025a04a457793a511064b9c00a80c9040214640048adb155a2c843b99459268e2b12100c12915de4e9495e88870252002400a8aef01924e9443f8883100a4b9c1008c0316f20dfc11d92df007e2f0464c82038c02515a100c5710b5e123c1bf8d8b163904a60b18129001200543bf877319962e0c6218cc9091e2c549d893dd10c619240dfc8953055058e1bf80028253139c0b181bf00120054396877f0ee6332c5c1837f03fe2f4ca358c1702520ebc9e441ffa4ee1e5a0f6d277153907a600a8b3a82c700540b1837b246e1dcc59d4163802a304c03b8be6825b07a40ac84e7025a0dfc3488015007e07b458a8163127107b6273812d0e1a15e425e8ded03fe4d4c4af8881070e23bccad81ec83ff0dfc01f81fb802a2cda0f4c15903d2)))) (q (q (ReplayFast.packedGroup 6 0xd0c3fb80550052003408a839526c222bc0bc80570daa60240324055805200341a1871700aa1de4030805b2e6e0f5c05d825905f622bc1ca9361109e0f440c48b1680b71c5c006802900aa1de403083d700b5018639882fd0fde132412c405b80aa1de41a183950e2e003401480550ef20d0c398936100b6044c264803d02f22e2c1a2405b86864d841a587310d5609640dc85550142032c3fb85b92ede564c0968189096e2c5c07b8d1e80ab1c5c01481fb0e620d2c1a1800d14ce337c1a480550ece1d8c2ca803d31ee532c02d819527824fa43a4817080ab1cc41a5834314ce337c15f82e100aa092c4c7806103d606f2030c24b306a10c4398979503ae078c1519389082a171a02ac179095e334a018c2bf05c2079ca7d83091536157a016c731051616e2014c05500621c5c006834307761dec014858d01f24b0c9b0837d227d00a62e2802905fa0bfc54d94fb0abd00a62e29737057e0df4014802d0be901560188717001a0d0c1dd87850ef601542e2806107761714b9b877b0e620afc1eb8029072a4d842dc8db303122bbc0b284e080c31cc417e82ff0fde36cc15f83d70c1e00a41ca93612de6019202ac3430e2e00342c6858702820eec01e94cb0ef60f5c9b083950ade1cc463a87850b4a0ce4270989b0ebe23c43ca83a100aa0bf40c78fab1e064c3c7f44055801a0d0c398814118ea1c5c1dd858d007a1dec1eb839526c2161ca65856f00621e7c3c2877b0b4a0d0c38b833909c2626c6a481670ebe062447488f12b2e0aa49f287910f2a07dc03e93e91dbe0e8430681ef0192053c30c81da80631c5c00683bb02821e141a480312ebe63dc2c6803d8e625fa403082fd022615540d840318e2e00341dd834b058600c42c39986806300c41a582c3286a0ad438b800d06860eec398814118ea1e1406a829d05361acc96182bf0ade171408084cf0fde1dec9b084e1019a15144768895007a0624b438f0b22fe45cc02a8fba81ab00c438b800d077605043bd80fd01aa177a07ec34301f24b0c398837d00c20a3c61740f98e620e5418583710395035638b800d0776171415f403186960b0ca1a82b506861cc40a08717001a0eec3c28349006200a401697350b725f6407e829701aa30bc5fe81b50aaa177c241849b019b1dec06640d58ef610c40808483019b4d84270989b093e23b444a80cd15ce2b445a48d610125033610486c4807b2bbc58092911639003601e800d08be114cbbc84d1099210dc21880cd25f203f48f240cd8bba0d2438b80f8807b003422f84532ef202642ac8553099210dc2189853016610d433286710cba1cc41a5834314ce14ec38b8491038e4bb44a0808311ca0fcc0fd8771070642840e9803d05fa033201ec33909d207e4595817902522abc38392b4801b1cc41a583430e2e035401880290b72003401e8157038e4bb44e58083079605fc0a581eb0c1d05fe1eb80310e6200a42dc936102b215540c24159a6c2157c3b1805a829700c41a581c7010612444a083cb25da052c0ac819d00c905660c4863315dd052e17d82ff0295055e06a800d007a0d241708031005200b43c285c9038a157c0c5818724824d2c0f381d132325d920a5d6310312084a01ec0d5001a0d2c170834307ae0e543bd876704964bb44e5855f2142073c920400d86960b8453580310e6200a42dc802d06861c5c2ea854f0a8e067c24881c725da272c4a08083034a0f2ca9184b326960744b5a800d007a42841ca40d586960d0c06a85d50922272c4a081a5033e06340ab80750295055e4bd81cb04a501d61ca8767042e01d20a5c00d0e620d2c1a18a670a76055c0bc400d8e620d2c1a18a670a761c5c1c1836926c21de4c1a8cdf029605e4133819b001a3d741c297cc81ab1cc41a18215128208644bd811301aa0e0c9b08779306a099c8aa40d58e62085410c856102261fdc15f834b038e020c4a092ed092205fc06a8023115e0f4c03240d58e62044c3fb81fb02b21d9c01f80d52275086610a82bf0696272c24884d1099e15540198217849e02ba0bfc34b02fe08562e482be82ff1cc424892ed06fa0a0c17f817f0fed084e9118aee82532bbc7d9915d02523b720a7c7070e7100367978f83001a3a32000c001029d040e0008102822b000408a410980020422108c0012071011600080448417000449542098002314a103c00126e90806000894283ff000449f41fb80021e1a0fcc001165907d60008b0e83db000456941e980022ce20f2c001163d077e0008ae883b700045a841d5800215b20e4c00115f906fe0008aba837b000434b41a380022d2a070c0e12645066e0008adb15d22b9c56c8cef15b906268bf916f09b23d920bfc4cf09a209241028099057e00cc05e81b1015e17244e540c981ca0324bce41719a3e05e20b1c14b1e8e06bca65817904ce3ebc811906d22b23d748a98f0504461044a70851b1e99057e9b0839500c90566000859524161e1a0a5c14b1f6205147af414b82963cc20abd13b1d5e3fa478189691f5504b61f280ca80ab13b402a41298b4e052c2758feb1b4a3ac208ece5d02f10326207841114c102e616e945f2cda5ea205ac343016a0df4a2f4099876a134404c40b5816a0c041a08b8d0a720b1c34786ad05e902d61a1837d122d025617397d6812700045aa40798a061732037c77b31bd01a63bd974280c3) (q (ReplayFast.packedGroup 6 0x31e972866111fa2b3a05fcb1b25ca2c02048c091162a17cc59a92a528b502462ba805b123a23a4ccc408b86e6000a034caad00d22abc0488abd01161c1c554878d272605e403d8aaa80d3024455e80690cf2111c1df8ab880d3024455e80bf00d205e205fcaad01222af4045873d11ba1c9438384bf1aca2aac2cb80bf154a031ca1992bf05aa2a9a05fc0912f1e2af2048c0bf15521a140488ab125361094555873d0192032c46b8ab723e21c2c951856510e22a9c13e8aac812302fc3a98091028205e2065d2e5017d032635080c7a5ca2ada05fcaa9155e2ab438687530e0e60a49508ab130fa235c0488aab245605e4c1f85870ace2a9cbcc83870aca05b4c324091957a02445528987071a2a9a048c5a5157a02fc0fd8ab9000602442b7857b0af22aac55784311a0502465568707012233cc1c3870b154e029c55b40bf95522af4342873d11ae47c447e8aaf0af24b5c99a8ab681172ac405f808b0cfe2ae2045caad018e2abc05f808b19de2aac2ca978e818f157405fcaa5302a2a9c05f8aa928e2235c91597b702da13f205fcaa5302a2a9c5578b61155902ae35b92bf28fa0e442ca802081171adc04540a981c6472a040c78501025d14126802310b902860bd972c81231b5cc9a408f86821942041c7310682037203ed669004101d639d873d0dc64fd2033c5eb018d01862bf80d880bf19bc9c788af0e32106c38d93fd0fed0086b39802080b74a543c88a8680af2b440498b1d165605a49e2402188ea00840ea80570eda1dc42b7847502f255ec051805b011e099c02f806103ca07e40e4851b3212394472a82571115018623a81790ee215bcabd826700be1a7c39286791d4a01845778aad23f6066c1c2873d0892095c46f40618e4a64d467788df15e225dc12b85ed1651017e0fa8b031602486446c99348043015c3b6847502f20084abd800b0146016c02f81f516062c04392851b0e2a12f43839935225a45fc73188d7061e1e8a02fc47502f2015c010957b00b6028c3b6800b0ee2122402f81e503f2146c04791be80bf55ec2b7847502f2017c33c869f09123a9455691fb03360e1488e80ab073a28aa02fc679091264d446f88e1112a1e4c4db85b3056a06ec39b405b958a2b0c5638cef03d9008602b847502f200845628ac915863e240f6402180ae1dc42b7847500b611d42578021070a06da02dc17900b60ddc13384af22a9016e02d81f503ca07a40df867d0576149a02dc67900b62c04582985b02da511202dc67909121a7c7528ab11aca2ab202bc7710ade024c58e8057166e506c57d4057812611d40bc8b1d0e0e2c342b7957b1656146c9f18afa80ab1dec94f40458c5227549419406807b1e14c8080e9230900e638f800b0e3100c6343870704c66574cbe8607012259fc1de9574805f02d40fd4027805e009c09b8334805312340bc402184ce45e200ec10526b60992008c10912f500365688b1d01262b9c55c81690e0e034a005c3430042002c014800d0e621c5cbec8011003a1de43b387630b26165401e94cb095e00c43f7818f0aa615240ac834502f100c601480210e2e00340058011003a16542c9803d29961d8c3b3837d0e6206cc2ab8030803b0df412c806114d606e40d982e1017e081409684b68023002c1be80210052003439880b30a8e1fdc3f78045017e02f425b85b9076e00e40fd868f003a004414240398042151c059873100161fbc006802906fa011405e80bf0ece1d8c6468031985e514a010c00b001a0d0c39880210ef200c405997d906fa00e4380854f2a961d9402a805705fe09b40d7405786fa623418440558e621d9414c8c2f00ea0a4cb9a40398e621c5c0148021001a002c3bc803101660df41a587f70ac6618c0cb85b905060b0c1db811c80630df415f803105c209140f39735061200e40da885925e900e60c7829306421dc2010c00b0052003438b837d00425cdc05d82588043002c01481fb0e6202cc4be400b801a1cc402a800b0a96151c08987ef035e00840478b8b02290086005803900aa1cc42a387ef0a96003408987f712f600a438b80210ef21d9c2c9859502c605e43a1811903350086006873100aa002c2a387ef0a96044c0d794b90166045400e802080731cc44e240218d5a1b6c398830b2b2d007636586d11011004632f86671012323a005c055016600a400683430e621c5c02d857d00ca017c0058779072a4d8402b80110d921b3c1e680a9049600b2005c05500ce06b417d805b0166158c014800b1b66183c03e400b80aa045403381ad05f60bf402d806500be0d0c39882b314d631d4059800d06920d2c38b800b037a00743b880f300ad0076398924d054219cc125807480175dbc3078f4f323e049404183fd05a239fc010874300160af415b8ab880173a143cf87991b82002c01c8f75003a3dbc6858f3880cf016c00687170e6200a402a80b30686019402f8067035e0bfc2b18e5d002236cc307815f0ef201f625781bd01ad019ea5c8e5d1716569c2578415245901961b9825280bf00a40bc405b805205e402a81990a9e065c0c18731030216e402d8779001a064c38b834b0686299c3cf94b70fee1c0c059814900520d24aa587651cba4b6c25783b7118a112c0bb84b72a66059c7c2847701e25dbc02f8067021e01945c48bd91e0d019629085a9134a3ba202dc7170e62) (ReplayFast.packedGroup 6 0x1cc38b800b21ae07842088155001e3e7400985a503aa434a009c04b03825a643ee82230f7a41741e082ff1e95003e003807307360d0c6f0896a800f432c81080730006001c7d58051028e012c072800f00be004a007ceaf007e41ac10f800e800f40840018eaf1c160394039805f009a00fc8358051000e3d6c08682f30e2e44f40aa800f1b7a013c84c91390fbe4d52003c0e5029a001c007404d80e64084001805f05e20134028801385fe3d6c0a68eaf01ca004c12a800e80bf089c8a140518e2e450c208913c8027004c001404d9c16013c026913921321f7c1948c748027039417f8f5b01123eac0a68eaf275624544e187f10f82048c0098717227a0cc4b4391432272548484c903d0652073c1758609310d003e01b80e10f364a1400787ed1eb6077417f906a806b1e1401a99011b4e027436f4035863e1e140018063006a24344848af10cde169482b8aef0e0e516c25e88dd10c2017c0028051334a0394c8089650a32477c7eb84df09b6089c0a2840b2d31017e02f990102d603d202fc7850006018c02f8785010a01fc0354063834a068201ac785006a0144031808500fe070c035c0fb023d018e01a805f80a203d4c8040518f0a44cc002839d078a415a01ac785320214d402f97fb01da11b425a9212802f005cbc783930e5e0cac01a80171192602c0ef872b012607243bd81792f1e0e4c35b81f900c61654028406383f2024c0e481790ade006c031888b32120792031c4230cf625dc03881da802f602c00b405183d201440f2401783da072435b8035012607fc10081df03ca0e1403d8d9f02f2123c035801b095e108c00b81bf015207a42648593017650d453281a307de018c0ed40a98a7615cc0ea80a880d700d404981c903ca1adc0f681df00f6367c0bc848f25ca076c0b981a3019207a4212806b286a06fa035c72b0cf601aa064c1ed03be01ec2cb86a680f707940e48035012607e4051807b02f2014401c81e880f7079425e80350126072433d86b70ef601ecaac93a3003607a42b7848731e6319443f888310a64b9c409934717b102461c9872f068630443288bb119b500d633f809103d203240fc803518e6077c0bc81ed0ef207249d288832e824b9c9a381be81935b7c2cb801b18e6077c04881e9006a0efc3bc81a30cfe07b416a872902f2079433584bf2fde1c249e581da817f092c127802c8123024407781f88123072401a8179077e04fc0d1801b3246079201ad92d03d20efcb6f81e5034615bc0e4813d2771006e00d80c91621006e0fa80bf006a2c04c9a88d723e2006c5f080910a5903265808035019202fc0bc80cd1606028c28d8373302a2c142cd857122bd033606480cd0b264afa066c0cd017e00d435d8267095e07548aa40cd86e6032201ac1f5161a00d45808075162203bc1df96df0a1e2c1201acb0d16062c0425e80bf02f2146c0698b110e1a2f8406681f5027221a427983d5026665141dc938f006a2c2409a8b0a81a702fc0bc81f516022c0c02088dd10c20efc58493b115d9033606681f481971adc01040c983ea02fc0bc8b0128b6237443488610e0e0324588872f01960c341c9978f02a215bc58580d316065254388892081a71cbc1c9832b2f1d032e0648b1103ea02fc0bc8b0128b6235c915870715b22b0c5b097e12f6e2c0c555816d09fa2c14a1a8b091b9e2bb2064cad9070e07d405f8b010036516c5818be111ae1c34b0340bf83ea02fc56180c915b2032c58880cd04e9032e05f8ac301922b6416a81f50ef611d4c6f924d16061dac38a95590ade2c143208b0081932c0405f8ac303ea032458687073116235c8f8974b00aa2c4205fc1f501922c3433c80bf01962c44c4d80a728fa1d5458080750e0e4fe40c182b0819b1c1c58040cb871e11d205fc0bf0c4e2c4205fcad9070e02fc58280c9161a07d40a08b030e1a144458040bf81922c340fa8ad917c62aac1a1837d017e01d405c40c996020c7c5818aed03ea1c1c95084bd11ba2184c8085192826136c66b8b08812347c491592d732aa2c2c0538ad880eb006c0648127012201d406589bd1601032e00d80c9024e024403a945b137a235c56192bd23e22a3c1c4870f24f62b6432489852ec101d61f88ac9162a2c1438787070d4a01d49f540918036032409392e501960244c948b1481974b9400d80c90196033456284f9063e23a43c88e34819b1c2c2f687530e4e1c1c25f945b11ba235c46391f105a64a8c27c838326c209341b7816d32662b02065c0c9159e2c6c383827515ca341c57c40c9803614bc5c640c78d423b2205fc9bd15b22c04585870b0dfd01d63428af280371d4c00d80750082235c8f880bf061a031c06480e716be4a8a064d2d70bf1031e0bc801b0082235c95e80bf0aea5ee443d40bf82f201d402088d723e24af400d80bf17964b5ccab996d03e502fe0bc80750082235c8f880bf018e15d496b99571a51031e1f88ac92b162cda05fc04111ae47c405f9371012102fe02088d723e215d496b995726e22b3a048cb3509f22b2203ac01b2892060c00d4041a8b64d9c58c88a91c6a551c556401b82f2006c474879128b62b6c48e8b1511fa0e34562401b82f21d4c05f80910082006c95d807511ae48accaa8adf137a2b62020c75326c2255c02040bf82f21d4c0d492a3312602fc38380c716162b6413a94fd1585))) (q (ReplayFast.packedGroup 6 0x14009869d039200040df843b03be0794053947d2d8a1d540b680ad251e5dfc2b7820710fe2254c15848303160442000c005000220fc0ef400180260e1c0e4867b03d210940038017000a1c9c0f284bf1a22000495d81db254623b447588e9252a5dfc09d94350e12068a003c1e9000e10940e4400783f207a40028013321a4f4c350807b03b5001600981ed0e1e005c1c481e5000a072400381e902065e92003c009079e001a002c005018600260e4800703ca07b4009838902f2257c4c381e8800b004c0f6870f071249f44768897000a068c0f280210012076a010c62925160722004c00728921ccc08d82df0e061acc9f4862107660834024400580be00f40df80130d3a07b4387838924fa23b444a982b0906001c450802103b600140fb92390c3618341ea81c93216006c52e82a3290d00160f680130e1e0e2402f927d11da00f40df889500da07b4009870f0712017c93e803d0012005c0df82bb000a01ac2d28013040207fc0ad4009807a017c0df82bb03da004c1c4870f0d3a49f447688953056120c003824d001200ac399803714ba11e4b7c860d0c5a02341d681eb035600cc0e4801303da1c3c1c4805f24fa23b444a803d037e0aec34e8007317205e40438050806f0a64a43402b8d72005c90b860f0392297405480368013001c0f6801700261c3c1c4805f24fa23b401e81bf0042076c12682bb0cfa34fc318869d112a60ac207848311d621a410081ff00da1ae4004802b085e0eac1f58b9b0c1e07e40e481f13172124c0bc80372f1202a40d596fd0ade021c2c38a1305c607a201bc005006e0ab2004c007001225ea01bd4b901ba37ba004c1ed00261c3c1c4805f24fa23b401e81bf0042225415d806d0d72001c126869d3056120c16f8733006e01c4b4292170c1e197405481f108fa321c283800880e31ae400b800501ba0ab40688473019e03040e48def09025952036c01b32160722010c00705be1ccc9f4896307665d1c003820d0042512202fc00703da018c02f88e9252a001c009898728920dcc0f4808102da072410392f280cf263c00d405f802655b4352801b011210c400b801307122234951810300024b940ed403d9006001e003801303da1c3c1c4803d24fa23c43ca81df040223b440288e9240e2254110805d86fa003a003c017007a07b40ef8013012e017415a870f071249f44788795040223b440288e9240e2254110800f11d6203416a83950006027c003806b064601cc2d285db0bba172489e913b0262450202ec1ed007a077c00b80130e1e0e2493e88f10f2a0804476880511d2481c44a8221001e23ac1cf8339286a03540d181f900ce079201ec1ed03be005c1ca801307120174036803d02f2017c05d406d83da005c00981df071201741ca81db0d42620c007805f80be0df4865405d802607b40ef8017072a0ad402e81db0d42620cab9800f046e0194049923906fa0a1202ec013071200f4038817903ee017419c839d0e3e01b405dc1bf310605d4352857900364b940fc406d80da037cb3d8d930175027e0fb82b504860b1408b9454800f002c38b833900260e24547805d104e07dc1cf83a1056a0b1400382fb013e003c1218117050d027e19c8389151e209c1cf82bb01b205d2003c2b5055206ec003811701d6027c12180c081b3036410340358e5e0212006c035001900f601e800c81030204006403b8076003205ac0b50019037e34c800c8033006400640dd8d76045206cd9010019035e33f800c81ab1aec10840d393ae0032066c6bb0b750326277800c81870c7c00640bb89c60032055cc8f001902a635d97668047008c00640a1877e003204ed5470019024ec53800c81230d8c0064089944a0032042c97d001901feb6f800c80f74cd40064079a71e0032038d365001901b697d800c80d71aec0fd40698ef20032032c68f0019018e345800c80bf0b1c00640598952003202bc9b7003501563bd84d680a30dcc050404d83060192025c37300b100de380806c805319f40e6402182f60122006cb1d0126010446b922b11ba24dc49d8021069a1c1c392802902d22b44a1685d705aa08f411f800d169e50cc25f84c309825c42006c0370052024c0258021069a0034972801b15f60c640fe8740805300dc01480930096010446b92bd0aba34b201bc0290126012c02088dd10c200841a687071656015c28d949502425e3c3978c1128d60df403c80908053024c025804111ae48ac8f880210b4a2d5c03a810732a90086014816d006e00840558ae680432b9c01b802902da024ca3e947b257e0e4435b8b3705a615bc3208ad100421c54b1b8b2a806f024c383873b11ba235c028804b0b4a00dc0264051a58a024c383873b11ae2374026c869009a2d5a014c029258a024c5738e3511ba235c434804d30162d5a026c0930e0e01d459584bd009900a659b8093009616945738e3511ae4af4adc944f165600a4b1b8036809f0d0c05c404da3e21c3404992c702de655c96b838305a62b4474e8b4e809705e4025877b009a5d0c595404d80960154573877b09ce232402b404b81261c1c5ab807528b62cac46b98290e1a47c49158b37250e159c00d82c9307e5f1c33a8ae71ada05b4c32996480534b14014403f8736502a01bc0c316ad0056068812a8027005c00a400f80d206fa003c00707363a8406f80370006) (q (ReplayFast.packedGroup 6 0x21840028add15ae2b6c3839219276265142478ae3077201e2005c56f001e06940c6819f0006004c00585508027003c0d280030baa0752007c56f000a003c026856715ba2b5c0bc857900ee2baa007c00103420752004c0cd001900160078009002a0014000800702ba031c030801e801f002401080150026000459d8387000e2c5459187070e1a60940064009802a0084035817900260024007802516762c84000809d199d009600a8021000a0024007800100ea00ba010c01500421d9c0028009001e0df43d983412c4254ea010d78f0009007ea7e8b28802f01d400040158006002402e4013800a00240078015002623f405a40138026005600a8001120a235c8f880050012003c47e837d002e000c1c1815d009e49f4951850c802f1cc447e837d011d00560028009001e23f41be8003010630440174005802a00240078001000a005c39d88d7257a007c5648021158e63cc00d8025007605e49d28ac080430014562801f159212fc0008015002e1cec46b92bd069a01bc0bc89b3003600942cb807e803f000400a8009001e001400b873b11ae48ac00f8ac7016e295c27e80b305a605b401a8357004a0e0c065401f803e05e400080150012003c002873b11ba218456299450772507456693b11581007e00280170ea601543024017800a2b1400a8009001e0d34000936115aa01d4563870d30526094564806500021594352824300cd001600a8009001e0d340008275070a001400b839506fa000c89f815d03a9005e0008009001e0df4001801702f20054002873b11ae4af4c7188b911122144a1a820b003e246458a8b1931ce2c4c03480db00362bbc97280451635007e35b943506fa000416a8b61000205e400f8af11646373c593401f8002000c0bc873b11ae4af446e872500fa1d9c00f97ef097e006ca1992e5168e373c57c401f96662bcc0ea87ca802f0024007877b0285001600a8009001e0014000837d00060b541c293df02da13f403480a300710016000801504ea0024007837d00060574398834d072a01ac00589332a82001200ac0010e0e1c14004800f286a2c62004c017000200240bc834d002a4d846ab88e9004201d400f870725c25f8437792e3158d00860008b2102fa2b5200ac017000200240bc823b004201d44a5894716421c1ca2d88df11ae225c40292bd11fa005459d83832fde4b84c23801b05b60b6435c8343004e076454e862f00620ad45a680d30e3e032402c8532804f0d0c6159456802b00040bc80751642516c46b92bd11ba218446f88050e0e23f459d97ef097e006c00a83b909b614645c640158686009c09786b90d0e122c00a8033049e0abc15a825f04c207640589457268206444a94021861a005c000800902f208ec00f870728b62374470886110d21e4c0108383070e2cbc25e94950a3600ac2b78bf51b761cc401485b5090619a41ea815116a61c44be684f6805300043838383073600a2015c00102f21c1c5978383007e00a612f81d910210086000800902f2005c00f945b11ba21a44308707061a4b84c2386f50dde05b40108b2f292a146c27a8017165e00240bc856f17ea36ec35c8731086215f405f86730002516c46e88610e0e65141dc88df100a2bfc9d88b4d0052018a010c00902f2000400b801f25c21bbc343870717c6312ca20857900f62ca200fc00116422c4c1c385791ad5005e00b801f00422b143d9978f09f62e32010c001070a0b5440c401f8002035c0508ac519162c6200bc017000200240bc945b11ae48ac95e88df112a1c1cbf0872f04761a1c1a6802b00424e8ca14856f07060d5416986ef0e063e7c00f851b158e604cb19996c803f0004a2d88e10f26237443488610e0e137c4ed85b12f9a120c0dd92af003e2b1a015c02b0012035c0528b8c80570004004817928b6237c44a88050e0e5f8411d80030042080c034402180021a1c03482bb004a015a00bc0010e0e5f841a684bb0dea12fc25e87b325c22b2456380f3070655ea004c001001a002423a83830ef60d3400082bb1192355c037882901460e7c19c871c801300040098be30011004e0068000801305740008b210e0e5f84cdf8ad4800f000403a815c800b3a4c0424001801200043988005000e54ec2e88b8c800f001400082dd03ca00241be81bf0e62305c26884cf097623f40fc83430026001c01580170042159c18181790392076428d8ded0472031400d81a312a60242015c00500021cc460b84cf068623f4102973d012a17345c64021800200143988c17099e02fc16e834311fa002400b8021060e5cf4b368099005a0dac19940218e62305c26780bf09a20b7447e830103625614199809505460264057802c802f001c004837d037e08ec0028343002602c40d3889d1db601ec0ec81db03921a8434480428013001c0008731000a004c47e834305ba305c04194570666133c92b81d9012a08140168383013202e40ed82a505460a7c9518673015e23b433a80b1017a201422181be800f077c000818328fa0012000c005002607a40038001018605e4004801703be0b940f28377048e503c5fd836c802f001c00080c302f207a4009838703ca257c0e440098026001c00080c3040e001403d81db25ae23a494a88ed0d4217b40df817903d208040ff81c90e4e1094c4f868900a64bcc32a810b098e026a000c00703d2) (ReplayFast.packedGroup 4 0xa000c00081b715d500063a98007000600140008009157e4d8407f96f680130014001801715ba1c343a9800700022b6c3838a0530526094679817915be0e0c2c18153003617f45c64007800a000c0038aeb0002002403a8adc8013002446b91f1000200340bc80050af24b5ccab8ae500f62afa004c001000a516c56d40078026000e004800106e6000c0ae80070016261c399804b178e003c58a8b230e0e1c34c1283832a760fc2007c00106e6000c005800902ba001c33c873d0d3a235c8f8934f2e965b14563400b80020034004c009301601ac0454009b0160dcc00c8179130e0b7c39980090016347c007916322aa16ac813400f8f3a1672005c04b06e60b7c976940906e6006401180ab288d0026005800f0012004417c400f801e0022009c005036d003e00281b7000a000403a8aea8017002400580050002001c03a8aeb119201ba005c00906e6001c00140098002002c0078013002a0dcc0048002802b00140008adf02c22b5a009c00f00160014000817900262b7456f805b1112011c0208adb11ba235c3838861257a5254adb88ad085a0072009c3730006602c06e859d003251240c9818d041e1c5c72e400f8016159c0bc898700020104470879311ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36895 : (runProg 6 (evenMask 217) (s36895,get4 s36895 0) p36895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h79 h87 h90 h96 h102 h106 h116 h123 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36895 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,Z7405,(R u1 Z4 1)⟩,⟨Z941,Z4517,Z941,Z941⟩,⟨(R u4 Z1825 4),(R Z5547 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2581,Z6522,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z169 68),Z3739,(R Z7556 u64 64),(R u68 Z169 68)⟩,⟨Z1122,Z4680,Z1122,Z1122⟩,⟨Z2029,(R Z5754 u106 106),Z2029,Z2029⟩,⟨(R u53 Z2759 53),(R Z6730 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z387,(R (R Z4062 u15 15) u79 79),(R Z7681 u64 64),Z387⟩,⟨(R u90 Z1331 90),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2220,Z5994,Z2220,Z2220⟩,⟨(R u121 Z2944 121),(R Z6991 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4184,Z7788,(R u78 Z634 78)⟩,⟨(R u78 Z1546 78),Z5165,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2415,(R Z6286 u116 116),Z2415,Z2415⟩,⟨(R u124 Z3302 124),(R (R Z7172 u64 64) u116 116),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3595,(R Z7444 u30 30),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R Z4564 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,(R (R Z5653 u102 102) u106 106),Z1871,Z1871⟩,⟨(R (R Z2661 u116 116) u123 123),(R (R Z6561 u30 30) u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z206 65),Z3789,Z7599,(R u65 Z206 65)⟩,⟨(R u87 Z1169 87),Z4720,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2061,Z5792,Z2061,Z2061⟩,⟨(R u53 Z2817 53),(R Z6819 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z440,(R (R Z4090 u15 15) u79 79),Z7706,Z440⟩,⟨Z1366,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1366,Z1366⟩,⟨Z2253,Z6058,Z2253,Z2253⟩,⟨(R u124 (R (R Z3103 u116 116) u123 123) 124),(R Z7031 u46 46),(R u124 (R (R Z3103 u116 116) u123 123) 124),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4345,(R Z7812 u46 46),(R u78 Z692 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5443 u102 102),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R Z2452 u79 79),(R Z6342 u116 116),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3357,Z7232,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3647,Z7468,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1044 u23 23),Z4606,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z1946 u46 46),(R Z5683 u102 102),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2722 53),(R Z6626 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z277 u102 102),Z3832,Z7638,(R Z277 u102 102)⟩,⟨(R Z1205 u23 23),(R (R (R Z4954 u15 15) u79 79) u102 102),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u57 Z2091 57),Z5821,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2880 u64 64),Z6857,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4114 u15 15) u79 79),(R Z7738 u30 30),(R Z545 u79 79)⟩,⟨(R u90 Z1423 90),(R (R Z5038 u15 15) u79 79),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2319 u46 46),(R Z6129 u30 30),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7080 u116 116),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4390,Z7834,(R (R Z780 u14 14) u15 15)⟩,⟨Z1726,(R Z5472 u106 106),Z1726,Z1726⟩,⟨Z2486,(R Z6400 u64 64),Z2486,Z2486⟩,⟨Z3417,Z7272,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3710,Z7507,(R u4 Z152 4)⟩,⟨(R Z1100 u30 30),Z4645,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2007,Z5718,Z2007,Z2007⟩,⟨(R u117 Z2742 117),(R Z6670 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3878,(R Z7659 u64 64),(R u4 Z346 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4972 u15 15) u79 79),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2160,Z5859,Z2160,Z2160⟩,⟨(R Z2911 u116 116),Z6914,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4152 u106 106),(R (R Z7762 u30 30) u64 64),(R u68 Z583 68)⟩,⟨Z1476,Z5114,Z1476,Z1476⟩,⟨Z2346,Z6202,Z2346,Z2346⟩,⟨Z3237,(R (R Z7133 u30 30) u46 46),Z3237,Z3237⟩⟩,⟨⟨(R Z888 u26 26),(R Z4484 u102 102),(R (R Z7852 u64 64) u116 116),(R Z888 u26 26)⟩,⟨Z1790,Z5505,Z1790,Z1790⟩,⟨Z2503,(R Z6456 u30 30),Z2503,Z2503⟩,⟨Z3472,(R Z7303 u46 46),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3534,(R Z7424 u30 30),(R u1 Z10 1)⟩,⟨(R u87 Z950 87),Z4528,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1833 4),Z5555,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2605,(R Z6534 u30 30),Z2605,Z2605⟩⟩,⟨⟨(R u68 Z173 68),Z3759,(R Z7568 u30 30),(R u68 Z173 68)⟩,⟨Z1126,Z4690,Z1126,Z1126⟩,⟨Z2038,(R Z5760 u106 106),Z2038,Z2038⟩,⟨(R u53 Z2763 53),Z6742,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4073 u15 15) u79 79) u102 102),(R Z7686 u64 64),(R u1 Z404 1)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5006 u15 15) u79 79),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2228,Z6010,Z2228,Z2228⟩,⟨(R u57 Z2954 57),(R (R Z7000 u30 30) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4188,(R (R Z7796 u64 64) u116 116),(R u78 Z680 78)⟩,⟨(R u32 Z1560 32),Z5177,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2430,Z6302,Z2430,Z2430⟩,⟨Z3317,Z7191,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7450 u30 30),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z4572 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),(R Z5662 u102 102),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2667,(R (R Z6568 u30 30) u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z214 65),Z3797,Z7615,(R u65 Z214 65)⟩,⟨(R u87 Z1176 87),(R (R (R Z4909 u15 15) u79 79) u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2066,Z5798,Z2066,Z2066⟩,⟨(R u117 Z2834 117),(R Z6828 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),(R (R Z4096 u15 15) u79 79),Z7720,(R u90 (R u78 Z472 78) 90)⟩,⟨Z1375,(R (R Z5024 u15 15) u79 79),Z1375,Z1375⟩,⟨(R Z2267 u60 60),Z6074,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7036 u64 64) u116 116),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4354,Z7818,(R u78 Z696 78)⟩,⟨(R u1 Z1663 1),(R Z5448 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z6358,Z2461,Z2461⟩,⟨Z3375,(R Z7244 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3672,Z7476,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),Z4620,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1950 u46 46),(R Z5689 u102 102),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2728 53),Z6642,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3839,(R Z7642 u64 64),(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1215 87),(R (R Z4958 u15 15) u79 79),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u121 Z2121 121),Z5827,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2893,(R Z6868 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4118 u15 15) u79 79),(R Z7745 u30 30),(R u4 Z554 4)⟩,⟨(R u124 (R u90 Z1435 90) 124),(R (R Z5043 u15 15) u79 79),(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨Z2323,Z6146,Z2323,Z2323⟩,⟨(R Z3205 u122 122),Z7107,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u1 Z814 1),Z4405,(R (R Z7838 u46 46) u116 116),(R u1 Z814 1)⟩,⟨Z1736,Z5477,Z1736,Z1736⟩,⟨Z2490,(R Z6410 u30 30),Z2490,Z2490⟩,⟨Z3424,(R Z7277 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3719,(R Z7518 u46 46),(R u4 Z156 4)⟩,⟨Z1104,Z4652,Z1104,Z1104⟩,⟨Z2012,Z5726,Z2012,Z2012⟩,⟨(R u117 Z2747 117),(R Z6682 u116 116),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3882,(R Z7666 u64 64),(R u4 Z353 4)⟩,⟨(R u121 Z1277 121),(R (R Z4977 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,(R Z5915 u30 30),Z2194,Z2194⟩,⟨(R u57 Z2918 57),(R Z6936 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4157,(R (R Z7766 u30 30) u116 116),(R u68 Z590 68)⟩,⟨Z1496,(R Z5131 u102 102),Z1496,Z1496⟩,⟨(R u78 Z2384 78),(R Z6218 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3257,Z7146,Z3257,Z3257⟩⟩,⟨⟨Z897,(R Z4490 u102 102),Z897,Z897⟩,⟨Z1797,(R Z5525 u102 102),Z1797,Z1797⟩,⟨Z2507,Z6474,Z2507,Z2507⟩,⟨Z3491,(R Z7353 u30 30),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3583,Z7431,(R u1 Z14 1)⟩,⟨(R u87 Z961 87),Z4536,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1838 4),Z5564,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2611 u122 122),(R Z6541 u30 30),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u1 Z180 1),Z3775,(R Z7577 u64 64),(R u1 Z180 1)⟩,⟨(R u87 Z1158 87),Z4696,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2045,(R Z5773 u106 106),Z2045,Z2045⟩,⟨(R u117 Z2784 117),(R Z6763 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4078 u15 15) u79 79),(R (R Z7693 u30 30) u46 46),(R u65 Z421 65)⟩,⟨Z1343,(R (R Z5011 u15 15) u79 79),Z1343,Z1343⟩,⟨(R Z2238 u123 123),(R Z6026 u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z3013 57),Z7013,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4324 u102 102),(R Z7802 u64 64),(R u78 Z684 78)⟩,⟨(R u87 Z1594 87),Z5420,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2438,Z6314,Z2438,Z2438⟩,⟨Z3331,(R Z7198 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,Z7456,(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R Z4588 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1911 117),(R (R Z5668 u102 102) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2673,(R Z6594 u116 116),Z2673,Z2673⟩⟩,⟨⟨Z228,Z3803,(R Z7622 u64 64),Z228⟩,⟨(R u87 Z1180 87),(R (R Z4913 u15 15) u79 79),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2078 u102 102),Z5806,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u117 Z2844 117),(R Z6842 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4101 u15 15) u79 79),(R (R Z7728 u46 46) u116 116),(R Z515 u15 15)⟩,⟨(R Z1390 u123 123),(R (R Z5029 u15 15) u79 79),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u124 Z2276 124),Z6090,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7048,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4366,(R Z7822 u64 64),(R u78 Z700 78)⟩,⟨(R u65 Z1698 65),Z5456,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6370,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3382,(R Z7252 u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3682,(R Z7482 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),Z4628,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1986,(R Z5694 u102 102),Z1986,Z1986⟩,⟨(R u53 Z2734 53),Z6653,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u87 Z323 87),Z3861,(R Z7647 u30 30),(R u87 Z323 87)⟩,⟨(R Z1234 u96 96),(R (R Z4962 u15 15) u79 79),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2128 121),Z5839,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2900,(R Z6877 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z561 4),Z4132,(R (R Z7753 u30 30) u64 64),(R u4 Z561 4)⟩,⟨Z1461,(R (R Z5049 u15 15) u79 79),Z1461,Z1461⟩,⟨Z2330,(R Z6166 u64 64),Z2330,Z2330⟩,⟨(R Z3209 u122 122),(R Z7117 u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u65 Z843 65),Z4416,(R (R Z7842 u64 64) u116 116),(R u65 Z843 65)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5482,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2494,Z6426,Z2494,Z2494⟩,⟨Z3430,Z7284,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3727,(R (R Z7527 u30 30) u46 46),(R u68 Z161 68)⟩,⟨Z1113,Z4659,Z1113,Z1113⟩,⟨Z2018,Z5736,Z2018,Z2018⟩,⟨(R u117 Z2751 117),(R (R Z6698 u46 46) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3886,(R Z7672 u64 64),(R u68 Z367 68)⟩,⟨(R u90 Z1316 90),(R (R (R Z4993 u15 15) u79 79) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2207,Z5962,Z2207,Z2207⟩,⟨(R u57 Z2926 57),Z6968,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z619,Z4164,(R Z7775 u64 64),Z619⟩,⟨(R u90 Z1531 90),Z5144,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2402,Z6238,Z2402,Z2402⟩,⟨(R Z3263 u123 123),(R Z7159 u46 46),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u90 Z905 90),(R Z4497 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1808,Z5534,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6490 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3498,(R Z7382 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z7438,(R u65 Z20 65)⟩,⟨(R u4 Z976 4),Z4548,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),Z5570,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2635,(R Z6550 u30 30),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z187 1),Z3782,(R Z7588 u30 30),(R u1 Z187 1)⟩,⟨(R u87 Z1163 87),Z4708,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2052,(R Z5785 u106 106),Z2052,Z2052⟩,⟨Z2806,Z6787,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4083 u15 15) u79 79) u106 106),Z7699,(R u65 Z428 65)⟩,⟨Z1355,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1355,Z1355⟩,⟨Z2242,Z6042,Z2242,Z2242⟩,⟨(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z7024,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z688 78),Z4334,(R Z7806 u116 116),(R u78 Z688 78)⟩,⟨(R u32 Z1612 32),Z5425,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2448,Z6326,Z2448,Z2448⟩,⟨Z3351,Z7209,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3641,Z7462,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1030 53),Z4598,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1919 u102 102),(R Z5679 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2690 u60 60),Z6610,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z251,Z3827,(R (R Z7629 u46 46) u64 64),Z251⟩,⟨(R u32 Z1196 32),(R (R Z4917 u15 15) u79 79),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2082 u102 102),Z5816,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6848,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4106 u15 15) u79 79),(R Z7734 u30 30),(R Z540 u79 79)⟩,⟨Z1394,(R (R Z5034 u15 15) u79 79),Z1394,Z1394⟩,⟨(R Z2290 u106 106),Z6110,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7076,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z704 78),Z4380,(R Z7830 u116 116),(R u78 Z704 78)⟩,⟨Z1712,(R Z5464 u106 106),Z1712,Z1712⟩,⟨Z2482,(R Z6386 u46 46),Z2482,Z2482⟩,⟨Z3390,Z7259,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3691,(R Z7487 u64 64),(R u4 Z144 4)⟩,⟨Z1082,Z4634,Z1082,Z1082⟩,⟨Z2001,(R Z5704 u102 102),Z2001,Z2001⟩,⟨(R u117 Z2738 117),Z6661,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3874,(R (R Z7651 u30 30) u64 64),(R u4 Z339 4)⟩,⟨(R u57 Z1253 57),(R (R Z4968 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2151,Z5846,Z2151,Z2151⟩,⟨(R Z2907 u116 116),(R Z6900 u64 64),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4142 u102 102),(R (R Z7757 u30 30) u116 116),(R u68 Z574 68)⟩,⟨(R Z1471 u30 30),(R (R Z5056 u15 15) u79 79),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2339,Z6190,Z2339,Z2339⟩,⟨(R Z3232 u64 64),(R Z7126 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z864,(R (R Z4476 u102 102) u106 106),(R Z7847 u64 64),Z864⟩,⟨Z1782,Z5494,Z1782,Z1782⟩,⟨Z2498,(R Z6446 u64 64),Z2498,Z2498⟩,⟨Z3446,(R Z7291 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3733,Z7533,(R u68 Z165 68)⟩,⟨Z1117,Z4674,Z1117,Z1117⟩,⟨Z2025,Z5745,Z2025,Z2025⟩,⟨(R u53 Z2755 53),(R (R Z6710 u64 64) u116 116),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3942,(R Z7676 u116 116),(R u68 Z377 68)⟩,⟨(R u90 Z1322 90),(R (R (R Z4997 u15 15) u79 79) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2215,Z5978,Z2215,Z2215⟩,⟨(R u121 Z2939 121),Z6979,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4173,(R Z7783 u46 46),(R (R Z623 u14 14) u15 15)⟩,⟨Z1535,(R Z5156 u106 106),Z1535,Z1535⟩,⟨Z2407,Z6262,Z2407,Z2407⟩,⟨(R u124 Z3295 124),Z7164,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z926,(R Z4509 u102 102),Z926,Z926⟩,⟨Z1816,(R Z5542 u106 106),Z1816,Z1816⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6498,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3506,(R (R Z7394 u46 46) u64 64),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3530,Z7417,(R u1 Z7 1)⟩,⟨(R Z942 u23 23),Z4520,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1827 4),(R Z5550 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2582,(R Z6526 u116 116),Z2582,Z2582⟩⟩,⟨⟨(R u68 Z170 68),Z3741,(R (R Z7562 u46 46) u116 116),(R u68 Z170 68)⟩,⟨Z1123,Z4686,Z1123,Z1123⟩,⟨Z2030,(R Z5755 u106 106),Z2030,Z2030⟩,⟨(R u53 Z2760 53),Z6733,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4064 u15 15) u79 79),(R Z7682 u46 46),(R u1 Z389 1)⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z5003 u15 15) u79 79),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2222,Z5998,Z2222,Z2222⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z6992 u30 30),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u78 Z635 78),Z4185,(R Z7791 u46 46),(R u78 Z635 78)⟩,⟨Z1553,Z5171,Z1553,Z1553⟩,⟨Z2418,(R Z6290 u64 64),Z2418,Z2418⟩,⟨Z3304,(R Z7178 u30 30),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,(R Z7447 u30 30),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R Z4565 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),(R Z5655 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2662 u116 116),(R (R Z6562 u30 30) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z207 65),Z3793,(R Z7603 u116 116),(R u65 Z207 65)⟩,⟨(R u87 Z1172 87),Z4732,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2062,Z5795,Z2062,Z2062⟩,⟨(R u53 Z2818 53),Z6821,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z4092 u15 15) u79 79),Z7712,(R (R Z461 u14 14) u26 26)⟩,⟨Z1367,(R (R Z5021 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2255,(R Z6061 u30 30),Z2255,Z2255⟩,⟨Z3105,(R (R Z7033 u46 46) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z693 78),Z4346,(R (R Z7814 u46 46) u64 64),(R u78 Z693 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5444 u102 102) u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2453 u79 79),(R Z6346 u64 64),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3359,(R Z7234 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3649,(R Z7472 u116 116),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4608,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1947,(R Z5686 u102 102),Z1947,Z1947⟩,⟨(R u53 Z2724 53),(R Z6628 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,Z3833,(R Z7639 u46 46),Z281⟩,⟨(R u87 Z1209 87),(R (R Z4955 u15 15) u79 79),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u57 Z2093 57),Z5822,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2881 u64 64),(R Z6859 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z546,(R (R Z4115 u15 15) u79 79),(R (R Z7739 u30 30) u116 116),Z546⟩,⟨(R u124 (R u90 Z1424 90) 124),(R (R Z5040 u15 15) u79 79),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R Z2320 u46 46),(R Z6130 u30 30),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3199,(R Z7081 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z797 78),Z4397,(R Z7835 u116 116),(R u78 Z797 78)⟩,⟨Z1729,Z5473,Z1729,Z1729⟩,⟨Z2487,Z6402,Z2487,Z2487⟩,⟨Z3418,Z7273,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3712,(R Z7508 u46 46),(R u4 Z153 4)⟩,⟨(R Z1101 u30 30),Z4648,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2008,Z5721,Z2008,Z2008⟩,⟨(R u117 Z2743 117),(R Z6673 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3879,Z7661,(R u4 Z347 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4973 u15 15) u79 79),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2161 u46 46),Z5862,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2914 57),(R Z6916 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4153,(R (R Z7763 u30 30) u46 46),(R u68 Z586 68)⟩,⟨Z1479,(R Z5127 u102 102),Z1479,Z1479⟩,⟨Z2347,Z6206,Z2347,Z2347⟩,⟨Z3245,(R (R Z7136 u30 30) u64 64),Z3245,Z3245⟩⟩,⟨⟨(R Z890 u26 26),(R Z4487 u102 102),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1791,Z5508,Z1791,Z1791⟩,⟨Z2504,Z6462,Z2504,Z2504⟩,⟨Z3475,Z7311,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3550,Z7428,(R u1 Z11 1)⟩,⟨(R u87 Z954 87),Z4529,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1834 4),Z5558,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6536 u30 30),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u68 Z174 68),Z3761,Z7572,(R u68 Z174 68)⟩,⟨Z1127,Z4691,Z1127,Z1127⟩,⟨Z2040,(R Z5767 u106 106),Z2040,Z2040⟩,⟨(R u117 Z2780 117),(R Z6747 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4074 u15 15) u79 79) u102 102),(R (R Z7687 u64 64) u116 116),(R u1 Z405 1)⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R Z5007 u15 15) u79 79),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2230,(R Z6014 u46 46),Z2230,Z2230⟩,⟨(R u57 Z3010 57),(R Z7005 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4314,Z7797,(R u78 Z681 78)⟩,⟨Z1566,Z5182,Z1566,Z1566⟩,⟨Z2432,Z6306,Z2432,Z2432⟩,⟨Z3319,Z7195,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R (R Z7451 u30 30) u116 116),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z4573 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1887 53),(R (R Z5664 u102 102) u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2669,Z6570,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z218 65),Z3799,(R Z7617 u64 64),(R u65 Z218 65)⟩,⟨(R u87 Z1177 87),(R (R Z4910 u15 15) u79 79),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2073,Z5801,Z2073,Z2073⟩,⟨(R u117 Z2835 117),Z6833,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),(R (R Z4097 u15 15) u79 79),(R Z7722 u64 64),(R u90 (R u78 Z478 78) 90)⟩,⟨Z1379,(R (R Z5025 u15 15) u79 79),Z1379,Z1379⟩,⟨(R Z2268 u60 60),Z6078,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7038,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4356,(R Z7819 u46 46),(R u78 Z697 78)⟩,⟨(R u65 Z1689 65),(R Z5449 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,(R Z6361 u30 30),Z2463,Z2463⟩,⟨Z3376,(R Z7248 u30 30),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3675,(R Z7477 u116 116),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4624,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1977,(R Z5691 u102 102),Z1977,Z1977⟩,⟨(R u53 Z2729 53),(R Z6646 u116 116),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3840,(R Z7643 u30 30),(R (R Z307 u15 15) u23 23)⟩,⟨(R u87 Z1218 87),(R (R Z4959 u15 15) u79 79),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u121 Z2123 121),Z5834,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2894,(R Z6870 u46 46),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4119 u15 15) u79 79),(R (R Z7747 u30 30) u64 64),(R u4 Z555 4)⟩,⟨(R u124 (R u90 Z1436 90) 124),(R (R Z5045 u15 15) u79 79),(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨Z2325,Z6150,Z2325,Z2325⟩,⟨(R Z3206 u122 122),(R Z7108 u30 30),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u1 Z823 1),Z4406,(R (R Z7839 u46 46) u64 64),(R u1 Z823 1)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5479,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2491,Z6414,Z2491,Z2491⟩,⟨Z3425,(R Z7279 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3721,(R Z7522 u30 30),(R u4 Z157 4)⟩,⟨Z1105,Z4655,Z1105,Z1105⟩,⟨Z2013,Z5728,Z2013,Z2013⟩,⟨(R u117 Z2748 117),(R Z6686 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3883,Z7667,(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R (R Z4978 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,(R Z5947 u116 116),Z2196,Z2196⟩,⟨(R u57 Z2920 57),Z6940,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4158,(R (R Z7767 u30 30) u64 64),(R u68 Z592 68)⟩,⟨Z1497,(R Z5133 u102 102),Z1497,Z1497⟩,⟨(R u78 Z2390 78),Z6222,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R Z3258 u123 123),(R Z7148 u46 46),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u90 Z899 90),(R Z4491 u102 102),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1802,(R Z5526 u102 102),Z1802,Z1802⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6478 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3493,(R Z7356 u30 30),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3585,(R Z7432 u116 116),(R u1 Z15 1)⟩,⟨Z967,Z4538,Z967,Z967⟩,⟨(R u68 Z1848 68),Z5565,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2613,(R Z6545 u30 30),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z181 1),Z3776,Z7582,(R u1 Z181 1)⟩,⟨(R u87 Z1160 87),Z4702,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2046,(R Z5778 u106 106),Z2046,Z2046⟩,⟨(R u117 Z2786 117),(R Z6778 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4080 u15 15) u79 79),(R Z7694 u30 30),(R u65 Z422 65)⟩,⟨Z1346,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1346,Z1346⟩,⟨(R Z2239 u123 123),(R Z6028 u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3014 57),(R Z7018 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4326,Z7803,(R u78 Z685 78)⟩,⟨(R u87 Z1597 87),Z5422,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2439,Z6316,Z2439,Z2439⟩,⟨Z3337,(R Z7200 u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R Z7457 u46 46),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z4589,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),(R (R Z5671 u102 102) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2678,(R Z6600 u64 64),Z2678,Z2678⟩⟩,⟨⟨Z244,Z3806,Z7624,Z244⟩,⟨(R u87 Z1181 87),(R (R Z4914 u15 15) u79 79),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2079 u102 102),Z5807,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6843 u30 30),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z517,(R (R Z4103 u15 15) u79 79),(R (R Z7729 u46 46) u64 64),Z517⟩,⟨(R Z1391 u123 123),(R (R Z5030 u15 15) u79 79),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u124 Z2278 124),(R Z6094 u116 116),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7067 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4368,Z7824,(R u78 Z701 78)⟩,⟨(R u65 Z1700 65),Z5457,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6374,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3384,(R (R Z7253 u30 30) u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3684,(R Z7483 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),Z4630,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1990,(R Z5696 u102 102),Z1990,Z1990⟩,⟨(R u53 Z2735 53),Z6654,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3866,(R (R Z7648 u30 30) u46 46),(R Z329 u79 79)⟩,⟨Z1235,(R (R Z4964 u15 15) u79 79),Z1235,Z1235⟩,⟨(R Z2131 u106 106),Z5841,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2901,(R Z6878 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z563 4),Z4134,(R Z7754 u30 30),(R u4 Z563 4)⟩,⟨Z1464,(R (R Z5050 u15 15) u79 79),Z1464,Z1464⟩,⟨Z2332,Z6174,Z2332,Z2332⟩,⟨Z3211,(R Z7118 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),(R Z4472 u102 102),(R Z7843 u46 46),(R u65 Z849 65)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5487,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2495,Z6430,Z2495,Z2495⟩,⟨Z3441,(R Z7285 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3729,(R Z7528 u30 30),(R u68 Z162 68)⟩,⟨Z1114,Z4660,Z1114,Z1114⟩,⟨Z2021,Z5737,Z2021,Z2021⟩,⟨(R u117 Z2752 117),(R (R Z6700 u46 46) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z3898 u15 15) u79 79),Z7673,(R u68 Z371 68)⟩,⟨(R u90 Z1317 90),(R (R (R Z4994 u15 15) u79 79) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2210,Z5966,Z2210,Z2210⟩,⟨(R u57 Z2927 57),(R Z6970 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4165,(R Z7778 u46 46),(R (R Z620 u14 14) u15 15)⟩,⟨(R u90 (R u78 Z1532 78) 90),Z5147,(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,⟨Z2403,Z6246,Z2403,Z2403⟩,⟨(R u124 Z3291 124),Z7160,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u90 Z908 90),(R Z4500 u102 102),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1813,Z5535,Z1813,Z1813⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6492 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3500,(R Z7384 u46 46),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7439,(R u65 Z21 65)⟩,⟨(R u4 Z978 4),Z4552,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),Z5571,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2639,(R (R Z6553 u30 30) u46 46),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z192 1),Z3783,(R Z7594 u30 30),(R u1 Z192 1)⟩,⟨(R u87 Z1164 87),Z4713,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2053,(R Z5788 u106 106),Z2053,Z2053⟩,⟨(R u53 Z2807 53),(R Z6789 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4084 u15 15) u79 79) u106 106),Z7700,(R u65 Z430 65)⟩,⟨Z1358,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1358,Z1358⟩,⟨Z2243,Z6046,Z2243,Z2243⟩,⟨(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),(R Z7026 u64 64),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z689 78),Z4338,(R Z7807 u64 64),(R u78 Z689 78)⟩,⟨(R u32 Z1614 32),Z5427,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2449 u79 79),Z6330,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3352,Z7221,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3642,(R Z7464 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),Z4600,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1928,(R Z5680 u102 102),Z1928,Z1928⟩,⟨(R Z2691 u60 60),(R Z6614 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z254 u14 14),Z3828,(R Z7631 u64 64),(R Z254 u14 14)⟩,⟨(R u32 Z1197 32),(R (R Z4919 u15 15) u79 79),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2083,Z5817,Z2083,Z2083⟩,⟨Z2859,(R Z6852 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4107 u15 15) u79 79),(R Z7735 u30 30),(R Z541 u79 79)⟩,⟨(R u32 Z1399 32),(R (R Z5035 u15 15) u79 79),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2295,Z6114,Z2295,Z2295⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7077,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z758,Z4385,(R Z7831 u64 64),Z758⟩,⟨Z1717,(R Z5465 u106 106),Z1717,Z1717⟩,⟨Z2483,Z6390,Z2483,Z2483⟩,⟨Z3412,(R Z7261 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3692,(R (R Z7488 u64 64) u116 116),(R u4 Z145 4)⟩,⟨Z1088,Z4636,Z1088,Z1088⟩,⟨Z2003,(R Z5707 u102 102),Z2003,Z2003⟩,⟨(R u117 Z2739 117),Z6662,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3875,Z7654,(R u4 Z340 4)⟩,⟨(R u57 Z1254 57),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2157 u46 46),Z5849,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2908 u116 116),Z6902,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u68 Z577 68),Z4146,(R (R Z7758 u30 30) u64 64),(R u68 Z577 68)⟩,⟨(R Z1472 u30 30),(R Z5090 u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2342,(R Z6193 u30 30),Z2342,Z2342⟩,⟨(R Z3233 u64 64),(R Z7128 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z877,(R Z4477 u102 102),(R (R Z7849 u46 46) u116 116),Z877⟩,⟨Z1787,Z5498,Z1787,Z1787⟩,⟨Z2499,(R Z6448 u64 64),Z2499,Z2499⟩,⟨Z3469,(R (R Z7292 u64 64) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3735,(R Z7537 u116 116),(R u68 Z166 68)⟩,⟨Z1118,Z4676,Z1118,Z1118⟩,⟨Z2026,Z5746,Z2026,Z2026⟩,⟨(R u53 Z2756 53),(R (R Z6712 u64 64) u116 116),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3958,(R Z7677 u64 64),(R u68 Z378 68)⟩,⟨(R u90 Z1325 90),(R (R (R Z4998 u15 15) u79 79) u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2216,Z5982,Z2216,Z2216⟩,⟨(R u121 Z2940 121),(R Z6981 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4174,Z7784,(R u78 Z631 78)⟩,⟨(R u78 Z1536 78),Z5157,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2409,Z6270,Z2409,Z2409⟩,⟨(R u124 Z3296 124),(R Z7165 u116 116),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z932,(R Z4511 u102 102),Z932,Z932⟩,⟨Z1817,(R Z5543 u106 106),Z1817,Z1817⟩,⟨Z2560,Z6502,Z2560,Z2560⟩,⟨Z3521,(R (R Z7397 u64 64) u116 116),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3531,(R Z7421 u116 116),(R u1 Z8 1)⟩,⟨(R Z943 u23 23),Z4522,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u4 Z1828 4),Z5551,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2583,(R Z6530 u64 64),Z2583,Z2583⟩⟩,⟨⟨(R u68 Z171 68),Z3756,(R (R Z7563 u46 46) u64 64),(R u68 Z171 68)⟩,⟨Z1124,Z4688,Z1124,Z1124⟩,⟨Z2032,(R Z5756 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2761 53),Z6734,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4066 u15 15) u79 79),(R (R Z7683 u46 46) u116 116),(R u1 Z392 1)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5004 u15 15) u79 79),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2224,Z6002,Z2224,Z2224⟩,⟨(R u57 Z2951 57),(R Z6995 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4186,(R (R Z7793 u46 46) u64 64),(R Z651 u79 79)⟩,⟨(R u32 Z1554 32),Z5173,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2428,Z6294,Z2428,Z2428⟩,⟨(R u124 Z3307 124),Z7182,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7448 u30 30),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R Z4567 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),(R Z5656 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2663 u116 116) u123 123),(R (R Z6565 u30 30) u64 64),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z208 65),Z3794,(R Z7604 u64 64),(R u65 Z208 65)⟩,⟨(R u87 Z1173 87),(R (R Z4906 u15 15) u79 79),(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2064,Z5796,Z2064,Z2064⟩,⟨(R u53 Z2820 53),Z6823,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4094 u15 15) u79 79),Z7715,(R Z462 u14 14)⟩,⟨Z1370,(R (R Z5022 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2264,(R Z6062 u30 30),Z2264,Z2264⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7034 u116 116),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4350,(R Z7815 u116 116),(R u78 Z694 78)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5446 u102 102),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2454,Z6350,Z2454,Z2454⟩,⟨Z3372,(R Z7237 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3651,(R Z7473 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),Z4614,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1948 u46 46),(R Z5687 u102 102),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2725 53),Z6634,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3835,Z7640,(R (R Z302 u15 15) u23 23)⟩,⟨(R u87 Z1211 87),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u57 Z2095 57),Z5823,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2883 u64 64),(R Z6861 u116 116),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4116 u15 15) u79 79),(R (R Z7740 u30 30) u64 64),(R u4 Z548 4)⟩,⟨(R u124 Z1429 124),(R (R Z5041 u15 15) u79 79),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2321,Z6134,Z2321,Z2321⟩,⟨Z3200,Z7083,Z3200,Z3200⟩⟩,⟨⟨(R u78 Z799 78),Z4398,(R Z7836 u64 64),(R u78 Z799 78)⟩,⟨Z1734,Z5475,Z1734,Z1734⟩,⟨Z2488,Z6406,Z2488,Z2488⟩,⟨Z3420,(R Z7274 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3713,(R Z7511 u64 64),(R u4 Z154 4)⟩,⟨(R Z1102 u30 30),Z4650,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2009,Z5724,Z2009,Z2009⟩,⟨(R u117 Z2744 117),(R Z6674 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3880,(R Z7663 u46 46),(R u4 Z351 4)⟩,⟨(R u121 Z1274 121),(R (R Z4974 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2162 u46 46),Z5868,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2916 57),(R Z6931 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4154,(R (R (R Z7764 u30 30) u46 46) u116 116),(R u68 Z587 68)⟩,⟨Z1487,(R (R Z5128 u102 102) u106 106),Z1487,Z1487⟩,⟨Z2377,Z6210,Z2377,Z2377⟩,⟨Z3246,(R Z7141 u46 46),Z3246,Z3246⟩⟩,⟨⟨(R u90 Z892 90),(R Z4488 u102 102),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1793,(R Z5521 u102 102),Z1793,Z1793⟩,⟨Z2505,Z6466,Z2505,Z2505⟩,⟨Z3488,(R Z7339 u46 46),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,Z7429,(R u1 Z12 1)⟩,⟨(R u87 Z956 87),Z4530,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1836 4),Z5559,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6537 u30 30),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z175,Z3762,Z7573,Z175⟩,⟨Z1128,Z4692,Z1128,Z1128⟩,⟨Z2042,(R Z5768 u106 106),Z2042,Z2042⟩,⟨(R u117 Z2781 117),(R Z6754 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4075 u15 15) u79 79) u102 102),(R Z7688 u30 30),(R u65 Z415 65)⟩,⟨Z1341,(R (R Z5008 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2233,Z6018,Z2233,Z2233⟩,⟨(R u57 Z3011 57),Z7009,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4316,Z7800,(R u78 Z682 78)⟩,⟨(R u87 Z1590 87),Z5186,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2433,(R Z6309 u30 30),Z2433,Z2433⟩,⟨Z3321,Z7196,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R (R Z7452 u30 30) u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z4576 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1891 53),(R (R Z5665 u102 102) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2670,Z6574,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z219 65),Z3800,(R Z7619 u46 46),(R u65 Z219 65)⟩,⟨(R u87 Z1178 87),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2076,Z5802,Z2076,Z2076⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6835 u46 46),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z493,(R (R Z4098 u15 15) u79 79),(R Z7723 u46 46),Z493⟩,⟨Z1384,(R (R Z5027 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2273,Z6082,Z2273,Z2273⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7042,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4362,Z7820,(R u78 Z698 78)⟩,⟨(R u65 Z1692 65),(R Z5450 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,(R Z6362 u30 30),Z2472,Z2472⟩,⟨Z3378,(R Z7250 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3677,(R Z7478 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4625,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1982,(R Z5692 u102 102),Z1982,Z1982⟩,⟨(R u53 Z2731 53),(R Z6650 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u87 Z310 87),Z3841,(R Z7644 u30 30),(R u87 Z310 87)⟩,⟨Z1221,(R (R Z4960 u15 15) u79 79),Z1221,Z1221⟩,⟨(R u121 Z2125 121),Z5837,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2895,Z6871,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4120 u15 15) u79 79),(R Z7749 u30 30),(R u4 Z557 4)⟩,⟨Z1447,(R (R Z5046 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2326,(R Z6154 u46 46),Z2326,Z2326⟩,⟨(R Z3207 u122 122),Z7112,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u1 Z828 1),Z4408,(R Z7840 u116 116),(R u1 Z828 1)⟩,⟨(R Z1761 u102 102),Z5480,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2492,Z6418,Z2492,Z2492⟩,⟨Z3427,Z7280,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3725,(R Z7525 u30 30),(R u4 Z158 4)⟩,⟨Z1108,Z4656,Z1108,Z1108⟩,⟨Z2014,Z5731,Z2014,Z2014⟩,⟨(R u117 Z2749 117),(R Z6690 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3884,Z7670,(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z4991 u15 15) u79 79) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z5954,Z2198,Z2198⟩,⟨(R u57 Z2921 57),(R Z6942 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z599,Z4160,(R (R (R Z7768 u30 30) u64 64) u116 116),Z599⟩,⟨Z1498,(R Z5134 u102 102),Z1498,Z1498⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6226 u116 116),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3259 u123 123),Z7149,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u90 Z901 90),(R Z4492 u102 102),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1803,(R Z5528 u102 102),Z1803,Z1803⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6482,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,(R (R Z7361 u30 30) u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3586,(R Z7433 u64 64),(R u1 Z16 1)⟩,⟨Z970,Z4540,Z970,Z970⟩,⟨(R u68 Z1851 68),Z5566,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2623,(R Z6546 u30 30),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z182 1),Z3778,(R Z7586 u116 116),(R u1 Z182 1)⟩,⟨(R u87 Z1161 87),Z4704,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2047,(R Z5779 u106 106),Z2047,Z2047⟩,⟨(R u117 Z2788 117),Z6781,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4081 u15 15) u79 79) u106 106),(R (R Z7695 u30 30) u116 116),(R u65 Z424 65)⟩,⟨Z1347,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1347,Z1347⟩,⟨(R Z2240 u123 123),Z6030,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z3015 57),(R Z7021 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4328,(R Z7804 u46 46),(R u78 Z686 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5423,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2441,Z6318,Z2441,Z2441⟩,⟨Z3339,(R Z7201 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z7458,Z35⟩,⟨(R u68 Z1013 68),Z4592,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1914 117),(R Z5673 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2679,Z6602,Z2679,Z2679⟩⟩,⟨⟨(R Z249 u14 14),Z3823,(R Z7625 u116 116),(R Z249 u14 14)⟩,⟨Z1182,(R (R Z4915 u15 15) u79 79),Z1182,Z1182⟩,⟨(R Z2080 u102 102),Z5809,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u117 Z2846 117),(R Z6845 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z523,(R (R Z4104 u15 15) u79 79),(R Z7730 u116 116),Z523⟩,⟨(R Z1392 u123 123),(R (R Z5031 u15 15) u79 79),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u124 Z2285 124),(R Z6098 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3158,Z7070,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z702 78),(R Z4374 u102 102),(R Z7827 u46 46),(R u78 Z702 78)⟩,⟨(R u65 Z1703 65),Z5462,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6378,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3385,(R Z7254 u30 30),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3689,(R (R Z7484 u46 46) u116 116),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,Z4632,Z1076,Z1076⟩,⟨Z1995,(R Z5697 u102 102),Z1995,Z1995⟩,⟨(R u53 Z2736 53),Z6655,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z334,Z3868,(R Z7649 u30 30),Z334⟩,⟨(R u57 Z1248 57),(R (R Z4965 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2138,Z5842,Z2138,Z2138⟩,⟨Z2905,(R (R Z6880 u46 46) u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z564 4),Z4136,(R (R Z7755 u30 30) u46 46),(R u4 Z564 4)⟩,⟨(R Z1469 u30 30),(R (R Z5052 u15 15) u79 79),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2334,Z6182,Z2334,Z2334⟩,⟨Z3230,Z7122,Z3230,Z3230⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4473 u102 102) u106 106),(R (R Z7845 u46 46) u64 64),(R u65 Z851 65)⟩,⟨Z1765,Z5488,Z1765,Z1765⟩,⟨Z2496,Z6438,Z2496,Z2496⟩,⟨Z3443,(R Z7286 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3730,(R (R Z7530 u30 30) u64 64),(R u68 Z163 68)⟩,⟨Z1115,Z4668,Z1115,Z1115⟩,⟨Z2023,Z5738,Z2023,Z2023⟩,⟨Z2753,(R Z6702 u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z372 68),Z3914,(R Z7674 u46 46),(R u68 Z372 68)⟩,⟨(R u90 Z1319 90),(R (R (R Z4995 u15 15) u79 79) u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2212,Z5970,Z2212,Z2212⟩,⟨(R u57 Z2928 57),Z6976,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4166,(R Z7781 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R u90 Z1533 90),(R Z5148 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2404,(R Z6253 u30 30),Z2404,Z2404⟩,⟨Z3292,(R Z7161 u116 116),Z3292,Z3292⟩⟩,⟨⟨Z913,(R Z4506 u102 102),Z913,Z913⟩,⟨Z1814,Z5538,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6493 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3501,(R Z7387 u64 64),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R Z7440 u46 46),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R Z4556 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1862 68),Z5573,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2658,(R (R Z6554 u30 30) u46 46),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z193 1),Z3784,(R (R Z7596 u30 30) u64 64),(R u1 Z193 1)⟩,⟨(R u87 Z1165 87),Z4714,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2055,Z5789,Z2055,Z2055⟩,⟨(R u53 Z2808 53),(R Z6792 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4086 u15 15) u79 79),(R Z7701 u46 46),(R u65 Z431 65)⟩,⟨Z1363,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1363,Z1363⟩,⟨Z2247,Z6050,Z2247,Z2247⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),Z7028,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z690 78),Z4340,Z7809,(R u78 Z690 78)⟩,⟨(R u32 Z1623 32),Z5429,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2450 u79 79),(R Z6334 u46 46),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3353,(R Z7228 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3644,(R Z7466 u116 116),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),Z4602,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,(R Z5681 u102 102),Z1937,Z1937⟩,⟨(R Z2692 u60 60),Z6618,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u78 Z262 78),Z3829,(R Z7633 u30 30),(R u78 Z262 78)⟩,⟨(R u32 Z1200 32),(R (R Z4920 u15 15) u79 79),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2086 57),Z5818,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2865,(R Z6854 u116 116),Z2865,Z2865⟩⟩,⟨⟨Z543,(R (R Z4108 u15 15) u79 79),(R Z7736 u30 30),Z543⟩,⟨(R u32 Z1400 32),(R (R Z5036 u15 15) u79 79),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2316 u46 46),Z6118,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7078 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u32 Z777 32),Z4386,(R (R Z7832 u64 64) u116 116),(R u32 Z777 32)⟩,⟨Z1720,(R Z5467 u106 106),Z1720,Z1720⟩,⟨Z2484,(R Z6394 u116 116),Z2484,Z2484⟩,⟨Z3413,(R Z7264 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3696,(R Z7502 u30 30),(R u4 Z146 4)⟩,⟨(R Z1097 u30 30),Z4642,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2004,(R Z5716 u106 106),Z2004,Z2004⟩,⟨(R u117 Z2740 117),(R Z6666 u116 116),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3876,Z7655,(R u4 Z341 4)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4970 u15 15) u79 79),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2158 u46 46),Z5852,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2909,Z6905,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z580 68),Z4148,(R (R Z7759 u30 30) u46 46),(R u68 Z580 68)⟩,⟨Z1473,Z5095,Z1473,Z1473⟩,⟨Z2344,(R Z6194 u30 30),Z2344,Z2344⟩,⟨(R Z3234 u64 64),(R Z7131 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z885 u26 26),(R Z4481 u102 102),(R (R Z7850 u46 46) u64 64),(R Z885 u26 26)⟩,⟨Z1788,Z5501,Z1788,Z1788⟩,⟨Z2500,(R Z6453 u30 30),Z2500,Z2500⟩,⟨Z3470,Z7295,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3737,(R Z7545 u64 64),(R u68 Z167 68)⟩,⟨Z1119,Z4677,Z1119,Z1119⟩,⟨Z2027,Z5749,Z2027,Z2027⟩,⟨(R u53 Z2757 53),Z6716,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4050 u15 15) u79 79),Z7679,(R u68 Z379 68)⟩,⟨(R u90 Z1326 90),(R (R (R Z5000 u15 15) u79 79) u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2217,(R Z5989 u30 30),Z2217,Z2217⟩,⟨(R u121 Z2942 121),Z6986,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4175,(R Z7786 u64 64),(R u78 Z632 78)⟩,⟨(R u90 (R u78 Z1543 78) 90),Z5158,(R u90 (R u78 Z1543 78) 90),(R u90 (R u78 Z1543 78) 90)⟩,⟨Z2412,Z6274,Z2412,Z2412⟩,⟨Z3298,(R Z7166 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R Z938 u23 23),(R Z4512 u102 102),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1818,(R Z5544 u106 106),Z1818,Z1818⟩,⟨Z2576,Z6506,Z2576,Z2576⟩,⟨Z3524,Z7399,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3533,Z7423,(R u1 Z9 1)⟩,⟨(R u87 Z948 87),Z4524,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1831 4),Z5552,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2585,(R Z6533 u30 30),Z2585,Z2585⟩⟩,⟨⟨(R u68 Z172 68),Z3758,Z7567,(R u68 Z172 68)⟩,⟨Z1125,Z4689,Z1125,Z1125⟩,⟨Z2033,(R Z5757 u106 106),Z2033,Z2033⟩,⟨(R u53 Z2762 53),Z6740,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4068 u15 15) u79 79),(R (R Z7684 u46 46) u64 64),(R u1 Z398 1)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5005 u15 15) u79 79),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2226,Z6006,Z2226,Z2226⟩,⟨(R u57 Z2952 57),(R Z6996 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4187,(R Z7795 u64 64),(R u78 Z679 78)⟩,⟨(R u32 Z1557 32),Z5174,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2429,Z6298,Z2429,Z2429⟩,⟨(R Z3314 u96 96),Z7190,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R (R Z7449 u30 30) u46 46),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R Z4568 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1883 53),(R Z5657 u102 102),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R Z2665 u123 123),(R (R Z6566 u30 30) u64 64),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z212 65),Z3795,Z7609,(R u65 Z212 65)⟩,⟨(R u87 Z1174 87),(R (R Z4907 u15 15) u79 79),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2065,Z5797,Z2065,Z2065⟩,⟨(R u117 Z2833 117),(R Z6825 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R (R Z4095 u15 15) u79 79),(R Z7719 u46 46),(R (R Z466 u14 14) u26 26)⟩,⟨Z1373,(R (R Z5023 u15 15) u79 79),Z1373,Z1373⟩,⟨(R Z2266 u60 60),Z6070,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7035 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4352,(R (R Z7817 u64 64) u116 116),(R u78 Z695 78)⟩,⟨Z1659,(R Z5447 u102 102),Z1659,Z1659⟩,⟨Z2459,Z6354,Z2459,Z2459⟩,⟨Z3373,Z7242,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3671,(R Z7475 u46 46),Z88⟩,⟨(R u117 Z1058 117),Z4616,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1949 u46 46),(R Z5688 u102 102),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2726 53),(R Z6638 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3837,(R Z7641 u116 116),(R Z303 u15 15)⟩,⟨(R u87 Z1212 87),(R (R Z4957 u15 15) u79 79),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u57 Z2100 57),Z5824,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2885 u64 64),(R Z6862 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4117 u15 15) u79 79),(R (R Z7744 u30 30) u46 46),(R u4 Z551 4)⟩,⟨(R u124 Z1430 124),(R (R Z5042 u15 15) u79 79),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2322,Z6138,Z2322,Z2322⟩,⟨Z3204,(R Z7085 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4404,(R Z7837 u46 46),(R (R Z809 u79 79) u96 96)⟩,⟨Z1735,Z5476,Z1735,Z1735⟩,⟨Z2489,(R Z6409 u30 30),Z2489,Z2489⟩,⟨Z3422,Z7275,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3718,Z7513,(R u4 Z155 4)⟩,⟨Z1103,Z4651,Z1103,Z1103⟩,⟨Z2010,Z5725,Z2010,Z2010⟩,⟨(R u117 Z2745 117),Z6678,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3881,(R Z7665 u116 116),(R u4 Z352 4)⟩,⟨(R u121 Z1276 121),(R (R Z4975 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z5914 u30 30),Z2189,Z2189⟩,⟨(R u57 Z2917 57),Z6934,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4156,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u68 Z589 68)⟩,⟨Z1495,(R Z5130 u102 102),Z1495,Z1495⟩,⟨(R u78 Z2378 78),Z6214,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3247,(R Z7144 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u90 Z895 90),(R Z4489 u102 102),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1794,(R Z5524 u102 102),Z1794,Z1794⟩,⟨Z2506,Z6470,Z2506,Z2506⟩,⟨Z3489,(R Z7342 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3581,(R Z7430 u46 46),(R u1 Z13 1)⟩,⟨Z958,Z4532,Z958,Z958⟩,⟨(R u4 Z1837 4),Z5560,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6538 u30 30),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z176 1),Z3763,(R Z7576 u116 116),(R u1 Z176 1)⟩,⟨(R u87 Z1157 87),Z4694,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2044,(R Z5770 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2783 117),Z6758,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4076 u15 15) u79 79) u102 102),(R Z7691 u30 30),(R u65 Z418 65)⟩,⟨Z1342,(R (R Z5010 u15 15) u79 79),Z1342,Z1342⟩,⟨(R Z2236 u123 123),(R Z6022 u116 116),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z3012 57),Z7010,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4322 u102 102),(R Z7801 u116 116),(R u78 Z683 78)⟩,⟨Z1592,(R Z5419 u102 102),Z1592,Z1592⟩,⟨Z2435,(R Z6310 u30 30),Z2435,Z2435⟩,⟨Z3323,Z7197,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7455,(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R Z4584 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1909 117),(R (R Z5666 u102 102) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2672,Z6582,Z2672,Z2672⟩⟩,⟨⟨Z225,Z3801,Z7620,Z225⟩,⟨(R u87 Z1179 87),(R (R Z4912 u15 15) u79 79),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2077 u102 102),Z5803,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u117 Z2843 117),(R Z6839 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4100 u15 15) u79 79),(R Z7727 u46 46),(R Z514 u15 15)⟩,⟨(R Z1389 u123 123),(R (R Z5028 u15 15) u79 79),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u124 Z2274 124),(R Z6086 u46 46),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7043 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4364,(R Z7821 u116 116),(R u78 Z699 78)⟩,⟨(R u65 Z1694 65),(R Z5453 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6366,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3380,(R Z7251 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3679,(R Z7479 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4626,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1984,(R Z5693 u102 102),Z1984,Z1984⟩,⟨(R u53 Z2732 53),(R Z6652 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u87 Z317 87),Z3854,(R Z7646 u30 30),(R u87 Z317 87)⟩,⟨Z1224,(R (R Z4961 u15 15) u79 79),Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z5838,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2899,(R Z6873 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z560 4),Z4130,(R Z7751 u30 30),(R u4 Z560 4)⟩,⟨Z1459,(R (R Z5047 u15 15) u79 79),Z1459,Z1459⟩,⟨Z2328,(R Z6162 u116 116),Z2328,Z2328⟩,⟨Z3208,(R Z7114 u46 46),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z840 65),Z4414,(R Z7841 u64 64),(R u65 Z840 65)⟩,⟨(R Z1762 u106 106),Z5481,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2493,Z6422,Z2493,Z2493⟩,⟨Z3428,(R Z7282 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3726,(R Z7526 u30 30),(R u68 Z160 68)⟩,⟨Z1110,Z4657,Z1110,Z1110⟩,⟨Z2016,Z5732,Z2016,Z2016⟩,⟨(R u117 Z2750 117),(R (R Z6694 u46 46) u116 116),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3885,(R Z7671 u116 116),(R u68 Z366 68)⟩,⟨(R u90 Z1315 90),(R (R (R (R Z4992 u15 15) u79 79) u102 102) u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2200,Z5958,Z2200,Z2200⟩,⟨(R u57 Z2922 57),(R Z6945 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z618,Z4162,(R Z7772 u46 46),Z618⟩,⟨Z1499,Z5141,Z1499,Z1499⟩,⟨Z2401,(R Z6230 u64 64),Z2401,Z2401⟩,⟨(R Z3260 u123 123),Z7158,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z903,(R Z4496 u102 102),Z903,Z903⟩,⟨Z1805,(R Z5531 u102 102),Z1805,Z1805⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6486 u116 116),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3496,(R Z7369 u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3587,(R Z7434 u30 30),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),Z4546,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z5568,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2634,(R Z6549 u30 30),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z186 1),Z3780,(R Z7587 u64 64),(R u1 Z186 1)⟩,⟨(R u87 Z1162 87),Z4707,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2050,(R Z5782 u106 106),Z2050,Z2050⟩,⟨(R Z2805 u102 102),(R Z6783 u30 30),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R (R Z7696 u30 30) u64 64),(R u65 Z427 65)⟩,⟨Z1349,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1349,Z1349⟩,⟨(R Z2241 u123 123),Z6034,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u124 Z3097 124),(R Z7023 u46 46),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4332 u106 106),Z7805,(R u78 Z687 78)⟩,⟨(R u32 Z1611 32),Z5424,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2444,Z6322,Z2444,Z2444⟩,⟨Z3341,Z7206,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3639,Z7461,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,Z4596,Z1023,Z1023⟩,⟨(R u117 Z1917 117),(R Z5675 u102 102),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2689,Z6606,Z2689,Z2689⟩⟩,⟨⟨(R Z250 u14 14),Z3826,(R Z7627 u46 46),(R Z250 u14 14)⟩,⟨(R u32 Z1193 32),(R (R Z4916 u15 15) u79 79),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2081,Z5813,Z2081,Z2081⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z6847 u30 30) u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z535,(R (R Z4105 u15 15) u79 79),(R Z7733 u30 30),Z535⟩,⟨(R Z1393 u123 123),(R (R Z5032 u15 15) u79 79),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u124 Z2287 124),(R Z6100 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7071,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4378,(R (R Z7829 u46 46) u64 64),(R u78 Z703 78)⟩,⟨Z1706,Z5463,Z1706,Z1706⟩,⟨Z2481,Z6382,Z2481,Z2481⟩,⟨Z3386,(R (R Z7256 u30 30) u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3690,(R (R Z7485 u46 46) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1079,Z4633,Z1079,Z1079⟩,⟨Z1998,(R Z5701 u102 102),Z1998,Z1998⟩,⟨(R u117 Z2737 117),(R Z6658 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3873,(R (R Z7650 u30 30) u116 116),(R u4 Z335 4)⟩,⟨(R u57 Z1250 57),(R (R (R Z4967 u15 15) u79 79) u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2150,Z5845,Z2150,Z2150⟩,⟨(R Z2906 u116 116),(R (R Z6883 u64 64) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4141 u102 102),(R Z7756 u30 30),(R u4 Z566 4)⟩,⟨(R Z1470 u30 30),(R (R Z5053 u15 15) u79 79),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2336,Z6186,Z2336,Z2336⟩,⟨Z3231,(R Z7124 u46 46),Z3231,Z3231⟩⟩,⟨⟨Z859,(R (R Z4475 u102 102) u106 106),(R Z7846 u116 116),Z859⟩,⟨Z1777,Z5493,Z1777,Z1777⟩,⟨Z2497,(R Z6442 u116 116),Z2497,Z2497⟩,⟨Z3445,(R (R Z7289 u46 46) u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3732,Z7531,(R u68 Z164 68)⟩,⟨Z1116,Z4672,Z1116,Z1116⟩,⟨Z2024,Z5742,Z2024,Z2024⟩,⟨(R u53 Z2754 53),(R Z6706 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3926 u102 102),Z7675,(R u68 Z373 68)⟩,⟨(R u90 Z1320 90),(R (R (R Z4996 u15 15) u79 79) u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2213,Z5974,Z2213,Z2213⟩,⟨(R u57 Z2929 57),(R Z6978 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4170,Z7782,(R (R Z622 u14 14) u15 15)⟩,⟨(R u78 Z1534 78),(R Z5150 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2406,(R Z6254 u30 30),Z2406,Z2406⟩,⟨Z3293,(R Z7162 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z917,(R Z4508 u102 102),Z917,Z917⟩,⟨Z1815,Z5541,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6494 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3505,(R (R Z7393 u46 46) u116 116),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R Z7442 u116 116),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R Z4560 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1865 u116 116),Z5576,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z6557 u30 30),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z202 65),Z3787,Z7597,(R u65 Z202 65)⟩,⟨(R u87 Z1166 87),Z4716,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2056,Z5790,Z2056,Z2056⟩,⟨(R u53 Z2809 53),Z6797,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z436,(R (R Z4088 u15 15) u79 79),(R Z7703 u116 116),Z436⟩,⟨Z1364,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1364,Z1364⟩,⟨Z2249,Z6054,Z2249,Z2249⟩,⟨(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),(R Z7030 u64 64),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z691 78),Z4344,(R Z7810 u116 116),(R u78 Z691 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5430,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2451 u79 79),Z6338,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3355,Z7231,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3645,(R Z7467 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),Z4604,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1945 u46 46),(R Z5682 u102 102),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2721 53),(R Z6622 u116 116),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3830,Z7637,(R u78 Z268 78)⟩,⟨(R u32 Z1202 32),(R (R Z4952 u15 15) u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2089 57),Z5819,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2878,(R Z6855 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4113 u15 15) u79 79),(R (R Z7737 u30 30) u46 46),(R Z544 u79 79)⟩,⟨(R (R Z1418 u26 26) u60 60),(R (R Z5037 u15 15) u79 79),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R Z2318 u46 46),Z6122,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3183 u30 30) u46 46),Z7079,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u32 Z778 32),Z4389,(R Z7833 u46 46),(R u32 Z778 32)⟩,⟨Z1723,(R Z5469 u106 106),Z1723,Z1723⟩,⟨Z2485,(R Z6398 u64 64),Z2485,Z2485⟩,⟨Z3415,Z7269,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3707,Z7504,(R u4 Z149 4)⟩,⟨(R Z1098 u30 30),Z4644,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2005,Z5717,Z2005,Z2005⟩,⟨(R u117 Z2741 117),(R Z6669 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3877,(R Z7656 u46 46),(R u4 Z345 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z4971 u15 15) u79 79),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2159 u46 46),Z5856,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2910 u116 116),Z6910,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4149 u106 106),(R Z7760 u30 30),(R u68 Z581 68)⟩,⟨Z1474,Z5101,Z1474,Z1474⟩,⟨Z2345,Z6198,Z2345,Z2345⟩,⟨(R Z3235 u64 64),(R Z7132 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z887,(R Z4483 u102 102),(R (R (R Z7851 u46 46) u64 64) u116 116),Z887⟩,⟨Z1789,Z5502,Z1789,Z1789⟩,⟨Z2502,(R Z6454 u30 30),Z2502,Z2502⟩,⟨Z3471,Z7301,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3738,(R Z7553 u46 46),(R u68 Z168 68)⟩,⟨Z1121,Z4678,Z1121,Z1121⟩,⟨Z2028,Z5752,Z2028,Z2028⟩,⟨(R u53 Z2758 53),Z6725,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z384,(R (R Z4052 u15 15) u79 79),(R Z7680 u116 116),Z384⟩,⟨(R u90 Z1328 90),(R (R (R Z5001 u15 15) u79 79) u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2219,(R Z5990 u30 30),Z2219,Z2219⟩,⟨(R u121 Z2943 121),(R Z6988 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4182,(R Z7787 u46 46),(R u78 Z633 78)⟩,⟨(R u90 (R u78 Z1545 78) 90),Z5164,(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,⟨Z2413,(R Z6278 u46 46),Z2413,Z2413⟩,⟨(R u124 Z3301 124),(R (R Z7169 u46 46) u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R Z940 u23 23),(R Z4516 u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1822 4),(R Z5545 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2580,(R Z6518 u46 46),Z2580,Z2580⟩,⟨Z3527,Z7402,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36895 ok36895)
