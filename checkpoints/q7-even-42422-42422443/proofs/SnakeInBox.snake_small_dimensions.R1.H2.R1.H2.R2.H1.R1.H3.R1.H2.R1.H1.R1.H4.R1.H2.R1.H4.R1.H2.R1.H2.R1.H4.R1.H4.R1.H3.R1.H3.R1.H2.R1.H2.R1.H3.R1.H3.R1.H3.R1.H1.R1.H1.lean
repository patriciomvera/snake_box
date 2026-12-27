import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s28960 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522863) (lf 1153043564356943952) (lf 90117)) (node (lf 10773348921001831055364) (lf 918829992099020846) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 112713566560397) (lf 1022399588180606988) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958091) (lf 855771899660337166) (lf 1958091) (lf 1958091))) (node (node (lf 1812045835) (lf 3424615) (lf 1812045835) (lf 1812045835)) (node (lf 15906349221) (lf 1144052854421438588) (lf 15906349221) (lf 15906349221)) (node (lf 1761491) (lf 1022405086409916438) (lf 1761491) (lf 1761491)) (node (lf 8892402629997261095088) (lf 846759199492243478) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1812111379) (lf 138549069406332) (lf 1812111379) (lf 1812111379)) (node (lf 8120639543) (lf 136353133035596) (lf 8120639543) (lf 8120639543)) (node (lf 191323345494092) (lf 846766896543399972) (lf 191323345494092) (lf 191323345494092)) (node (lf 13872496543862660726840) (lf 1044923081460219936) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 120409073868947) (lf 1080966174210916410) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369543875) (lf 9298276008120105762874) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777063) (lf 999906876060319812) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195139) (lf 7674737348549831868472) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 16644292728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232104501263) (lf 124807321583628) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980517101) (lf 1153022669206519822) (lf 16980517101) (lf 16980517101))) (node (node (lf 1207006482449645572) (lf 3457393) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11142328842320922066958) (lf 1026916379263418414) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16376168596) (lf 1044959918186889238) (lf 16376168596) (lf 16376168596)) (node (lf 2056437) (lf 140747555438614) (lf 2056437) (lf 2056437))) (node (node (lf 10268876947) (lf 1144009971924451374) (lf 10268876947) (lf 10268876947)) (node (lf 11585104749883086422042) (lf 139652339056726) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114587295) (lf 138001461329958) (lf 17114587295) (lf 17114587295)) (node (lf 1040507) (lf 8191246172719034187814) (lf 1040507) (lf 1040507))) (node (node (lf 103364428988556) (lf 1144026463994478597) (lf 103364428988556) (lf 103364428988556)) (node (lf 127008023109831) (lf 9298140911126400680014) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 17181728856) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178765) (lf 8560289150480558047288) (lf 3178765) (lf 3178765)))) (node (node (node (lf 122887) (lf 3457357) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 1116994972773449786) (lf 11879653541) (lf 11879653541)) (node (lf 122609439662223) (lf 1022407284896333838) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449927727) (lf 999877188910809102) (lf 7449927727) (lf 7449927727))) (node (node (lf 113810124955787) (lf 3391869) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715618958) (lf 8855464071760653877294) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804653068439) (lf 124804905238554) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389599349) (lf 1153043560733065242) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797335) (lf 16107044869) (lf 2214797335) (lf 2214797335)) (node (lf 105015911243935) (lf 136355548954736) (lf 105015911243935) (lf 105015911243935)) (node (lf 14899871904) (lf 140754334122032) (lf 14899871904) (lf 14899871904)) (node (lf 1153060609606975676) (lf 104465416519728) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 122606218076303) (lf 1035945571099918422) (lf 122606218076303) (lf 122606218076303)) (node (lf 7047159881) (lf 9298239994716249522262) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803301) (lf 7305631306099873546252) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293461) (lf 1153043563014766652) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335897) (lf 3359067) (lf 335897) (lf 335897)) (node (lf 12550791339) (lf 1026938373388664918) (lf 12550791339) (lf 12550791339)) (node (lf 14027448525) (lf 720657310883774484) (lf 14027448525) (lf 14027448525)) (node (lf 62129454063665) (lf 8191291198819703324692) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288604689) (lf 117656804573189) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 112162668904506) (lf 3959873587) (lf 3959873587)) (node (lf 51133398278171) (lf 882793494539173920) (lf 51133398278171) (lf 51133398278171)) (node (lf 8523800631) (lf 846764697050382368) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 112159246352438) (lf 1269787) (lf 1269787)) (node (lf 175925887369248) (lf 1135024762163740726) (lf 175925887369248) (lf 175925887369248)) (node (lf 107598678076773038304280612) (lf 882808887701962812) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445881521099734106334) (lf 1153043562209460272) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10805829785) (lf 1117018060974129252) (lf 10805829785) (lf 10805829785)) (node (lf 14698537163) (lf 9298276032309361573990) (lf 14698537163) (lf 14698537163)) (node (lf 893003) (lf 8560181039900245147660) (lf 893003) (lf 893003)) (node (lf 3326241) (lf 8560226107782356140102) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 90119) (lf 3277107) (lf 1153049062854688862) (lf 90119)) (node (lf 1026913085091496068) (lf 1035923582410866734) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1062963875027697860) (lf 1022405085738827788) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056395) (lf 1153012773601722382) (lf 2056395) (lf 2056395))) (node (node (lf 10403029131) (lf 3211625) (lf 10403029131) (lf 10403029131)) (node (lf 1062952877965000868) (lf 113261375242286) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14698602707) (lf 792716004433461270) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 140750240268310) (lf 974965) (lf 974965))) (node (node (lf 10403094675) (lf 95666571755566) (lf 10403094675) (lf 10403094675)) (node (lf 12416516248) (lf 125358150811726) (lf 12416516248) (lf 12416516248)) (node (lf 69825364451407) (lf 891802892817186852) (lf 69825364451407) (lf 69825364451407)) (node (lf 141303956283625) (lf 1153018272636338212) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12684894363) (lf 927853682484691020) (lf 12684894363) (lf 12684894363)) (node (lf 8412634141899923931268) (lf 9298185946023162839116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 124807858028614) (lf 131407143297191) (lf 131407143297191)) (node (lf 3416479) (lf 1153030368606601272) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 112160789856310) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644899552838074382) (lf 76972458442764) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676941) (lf 7674737325460087685134) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758472331) (lf 3391859) (lf 13758472331) (lf 13758472331)) (node (lf 105015240155303) (lf 9371783754641110941742) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232775721031) (lf 1022405086678351898) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056439) (lf 855775199000576026) (lf 2056439) (lf 2056439))) (node (node (lf 10256632912558071889926) (lf 13691314252) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015911211163) (lf 136354072559706) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245034143) (lf 140752723427366) (lf 122610245034143) (lf 122610245034143)) (node (lf 2089211) (lf 1044926379995103270) (lf 2089211) (lf 2089211))) (node (node (lf 105014166282395) (lf 1026933973798649934) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486466157489772093574) (lf 9298239990318203011150) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642281) (lf 140754334498910) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293453) (lf 104466221826108) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1171591) (lf 3178833) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 981896879556739148) (lf 15637815465) (lf 15637815465)) (node (lf 8781587041621250719886) (lf 1022418280012775438) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194343) (lf 5903633724897170210836) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600770206283894702214) (lf 3506557) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288719377) (lf 9372062977818008420398) (lf 3288719377) (lf 3288719377)) (node (lf 1108007568553951382) (lf 140754333941786) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 792721501253402656) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410069) (lf 16643981319) (lf 3825410069) (lf 3825410069)) (node (lf 105015844126878) (lf 139654620758136) (lf 105015844126878) (lf 105015844126878)) (node (lf 17181573280) (lf 882806688678707256) (lf 17181573280) (lf 17181573280)) (node (lf 14093884496544902529118) (lf 140750240481328) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 122608365592727) (lf 1135024762902249558) (lf 122608365592727) (lf 122608365592727)) (node (lf 14027399365) (lf 9371972930014716657754) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899561) (lf 6936768482219049484300) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227927) (lf 140750777466950) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1187975) (lf 3539291) (lf 1187975) (lf 1187975)) (node (lf 11879669925) (lf 1144031963700510806) (lf 11879669925) (lf 11879669925)) (node (lf 14027448465) (lf 792714904921833492) (lf 14027448465) (lf 14027448465)) (node (lf 13577312605488242360368) (lf 720658409657204758) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805715087) (lf 1294471) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 125356808634426) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 87967574720544) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17114800375) (lf 936853186835775520) (lf 17114800375) (lf 17114800375))) (node (node (lf 1270064576834265106) (lf 119855827861558) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 13356277955) (lf 1144046255204073526) (lf 13356277955) (lf 13356277955)) (node (lf 134705812644005) (lf 999902478013808700) (lf 134705812644005) (lf 134705812644005)) (node (lf 9408965512754617893054) (lf 846777890921480248) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2617548835) (lf 1080990363466727526) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 137998105337868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909355) (lf 140746884349964) (lf 909355) (lf 909355)) (node (lf 3260709) (lf 1044943972181147718) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 12483543098) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062962225558880396) (lf 1022408384273760268) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941613) (lf 8560081961807954444302) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3342697) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877964951692) (lf 126455514972206) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14698569875) (lf 1022420479572934678) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 8191246163922941165590) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 927837185984806917) (lf 12013723795) (lf 12013723795)) (node (lf 136351858360472) (lf 138552290541646) (lf 136351858360472) (lf 136351858360472)) (node (lf 14967070927) (lf 124805576327204) (lf 14967070927) (lf 14967070927)) (node (lf 1153058410315284712) (lf 6789194543922755797030) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805747853) (lf 1026932871938015237) (lf 10805747853) (lf 10805747853)) (node (lf 98530627489893313900199942) (lf 8412679181188222074958) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 140752723689542) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3547567) (lf 1153035866164822072) (lf 3547567) (lf 3547567)))) (node (node (node (lf 172037) (lf 3342661) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 131951999451190) (lf 7046766629) (lf 7046766629)) (node (lf 122609573945543) (lf 140754333827084) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941709) (lf 8560181040999756775438) (lf 1941709) (lf 1941709))) (node (node (lf 1679501) (lf 3375481) (lf 1679501) (lf 1679501)) (node (lf 131404458762415) (lf 8043744282121173909550) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232641372183) (lf 792718203456716826) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056419) (lf 6936804518712649908250) (lf 2056419) (lf 2056419))) (node (node (lf 118208171548823) (lf 14630469637) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224218816401005428890) (lf 131956697071716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699579551) (lf 846773493613166640) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727329235005) (lf 828759094633889840) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 122606352326807) (lf 1080977169327194190) (lf 122606352326807) (lf 122606352326807)) (node (lf 5436416071) (lf 9298140915524447191126) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404901) (lf 7674485122781442850828) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244303) (lf 891816086218522684) (lf 3244303) (lf 3244303)))) (node (node (node (lf 139271) (lf 3342673) (lf 139271) (lf 139271)) (node (lf 3959775267) (lf 1144026466142371916) (lf 3959775267) (lf 3959775267)) (node (lf 1712209) (lf 1022425976594284558) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 1153018271562596372) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795094032) (lf 14362001462) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1549304248486510664) (lf 1022408385615937568) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2007269) (lf 855785095008026656) (lf 2007269) (lf 2007269))) (node (node (lf 5973155865) (lf 16912449543) (lf 5973155865) (lf 5973155865)) (node (lf 139650795946142) (lf 1026922976333217846) (lf 139650795946142) (lf 139650795946142)) (node (lf 811043) (lf 124806918504504) (lf 811043) (lf 811043)) (node (lf 14093884496544902529118) (lf 8560181059691454447664) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140627843104918) (lf 1080983764853276677) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302231115) (lf 9298194966416557129828) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063144) (lf 855785093665849356) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195163) (lf 17181425756) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1253521) (lf 3318163) (lf 1253521) (lf 1253521)) (node (lf 12684976269) (lf 1135026963469008986) (lf 12684976269) (lf 12684976269)) (node (lf 16174948557) (lf 891794096724164628) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363537) (lf 1153018271696814102) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11879456909) (lf 112160790339660) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 138550948364346) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967331868874) (lf 1130525562998865952) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17114783959) (lf 7305793446681575456800) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550660251) (lf 136348502523958) (lf 12550660251) (lf 12550660251)) (node (lf 14161600707) (lf 8043744288718243676218) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 108864402645062) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 17249067257) (lf 1153024871048380472) (lf 17249067257) (lf 17249067257))) (node (node (lf 11476967587) (lf 1144040758250029158) (lf 11476967587) (lf 11476967587)) (node (lf 51132727140365) (lf 138001058127928) (lf 51132727140365) (lf 51132727140365)) (node (lf 109412288176133264657432618) (lf 7305586271203111387150) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211559) (lf 8560289158177139441734) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 1138823) (lf 1138823)) (node (lf 783718705347707014) (lf 14631026778) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 52232238784583) (lf 1022418279878557708) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501029) (lf 7305739393590442262542) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 139649654702126) (lf 25841409253391) (lf 25841409253391)) (node (lf 14094467220) (lf 1022431474689376278) (lf 14094467220) (lf 14094467220)) (node (lf 811059) (lf 82469546819606) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 981880385338818606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 126458199326806) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114587351) (lf 1022418281623388198) (lf 17114587351) (lf 17114587351)) (node (lf 1153058410315186360) (lf 1153024869840420902) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 846764701211852940) (lf 1080976068271767559) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 127007083520195) (lf 9298122896727891165262) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454243941) (lf 140754334384208) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227913) (lf 140749837107256) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1220741) (lf 3342663) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 963872585442574394) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945487) (lf 693632414584619022) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584211023) (lf 1153035863346249742) (lf 7584211023) (lf 7584211023))) (node (node (lf 81605370723237347941498886) (lf 3473785) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 9298122879135705120814) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609976631495) (lf 1022420479841370138) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 846761398515499034) (lf 1859763) (lf 1859763))) (node (node (lf 963857191877664902) (lf 15301640199) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1548475) (lf 131956831289446) (lf 1548475) (lf 1548475)) (node (lf 14966988961) (lf 96763667742768) (lf 14966988961) (lf 14966988961)) (node (lf 14020088513050675216444) (lf 8191201142220318539824) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 87421577519247) (lf 1144027563506122757) (lf 87421577519247) (lf 87421577519247)) (node (lf 5973286981) (lf 9150621006130030886998) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404873) (lf 5903633720499123699724) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178773) (lf 999902477678215228) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598021) (lf 3227993) (lf 598021) (lf 598021)) (node (lf 1400995) (lf 1080977170870698062) (lf 1400995) (lf 1400995)) (node (lf 12396576851988690042896) (lf 140752723230734) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114718383) (lf 8560117993903508357140) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957263) (lf 3539327) (lf 5435957263) (lf 5435957263)) (node (lf 16174686377) (lf 16107044918) (lf 16174686377) (lf 16174686377)) (node (lf 12691900403601495359512) (lf 1022418281220735008) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147479) (lf 828750298540867616) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780629) (lf 17046683655) (lf 10805780629) (lf 10805780629)) (node (lf 4094042145) (lf 981902372551442486) (lf 4094042145) (lf 4094042145)) (node (lf 1859747) (lf 140749837197368) (lf 1859747) (lf 1859747)) (node (lf 141304358887615) (lf 140749300236336) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 158331889188880) (lf 1135026961925505114) (lf 158331889188880) (lf 158331889188880)) (node (lf 13758980291) (lf 9298276031209849946212) (lf 13758980291) (lf 13758980291)) (node (lf 9150666052578913616040) (lf 1153024868095590412) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211553) (lf 140750642446404) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646745) (lf 3424613) (lf 1646745) (lf 1646745)) (node (lf 12685025421) (lf 1080990365010231398) (lf 12685025421) (lf 12685025421)) (node (lf 16174948497) (lf 140747421278228) (lf 16174948497) (lf 16174948497)) (node (lf 132506789224625) (lf 8560117995003019984918) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027202705) (lf 119857371734106) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 119860458373196) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956382669815962) (lf 140754333990944) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66527500640313) (lf 891800693055733792) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 927843786880041018) (lf 12550627467) (lf 12550627467)) (node (lf 11953832472922519257092) (lf 8855419042361449857082) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 127558584090728) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 17249050865) (lf 104465953423416) (lf 17249050865) (lf 17249050865))) (node (node (lf 12013887651) (lf 1144050653854679160) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114947084) (lf 1022395190134030348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941707) (lf 1153003977508569102) (lf 1941707) (lf 1941707)) (node (lf 3260715) (lf 1044949469739286608) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 122052099670104) (lf 155653)) (node (lf 11342749859) (lf 927837191353778222) (lf 11342749859) (lf 11342749859)) (node (lf 130306155323589) (lf 693631315072991244) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958059) (lf 7305631307199385174030) (lf 1958059) (lf 1958059))) (node (node (lf 1812062219) (lf 3457383) (lf 1812062219) (lf 1812062219)) (node (lf 15906152589) (lf 11677384750) (lf 15906152589) (lf 15906152589)) (node (lf 1794259) (lf 738672808904917014) (lf 1794259) (lf 1794259)) (node (lf 9445818464107209818288) (lf 8191201127926667378710) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1812127763) (lf 139648581017726) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136297) (lf 138552156323916) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 1022420480512458788) (lf 1826911) (lf 1826911)) (node (lf 141303956300009) (lf 999887084515459104) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8043618172539877081226) (lf 1116994971229945914) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13758963909) (lf 8486484170782192386124) (lf 13758963909) (lf 13758963909)) (node (lf 135805324288167) (lf 1044942872669610052) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227907) (lf 891813887195267128) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 16912728188) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465414) (lf 138001461116940) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177933) (lf 1153024868229808142) (lf 16175177933) (lf 16175177933))) (node (node (lf 1207006482650996740) (lf 3482023) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 97318524510375) (lf 1035923578652377134) (lf 97318524510375) (lf 97318524510375)) (node (lf 1761367) (lf 140752723296278) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 8560289131788860375062) (lf 2007267) (lf 2007267))) (node (node (lf 1220755) (lf 1105974) (lf 1220755) (lf 1220755)) (node (lf 105016045559963) (lf 125358956118106) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245099727) (lf 882796793074057254) (lf 122610245099727) (lf 122610245099727)) (node (lf 1007707) (lf 8560181054193896308774) (lf 1007707) (lf 1007707))) (node (node (lf 103364831641740) (lf 1144026464598868044) (lf 103364831641740) (lf 103364831641740)) (node (lf 7896134315035445444742) (lf 9298185947122674466894) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227497) (lf 17181925464) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195149) (lf 1153043562746331192) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3490125) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 1135009371282964538) (lf 12416524453) (lf 12416524453)) (node (lf 131405532684431) (lf 747675610113163278) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735119) (lf 8560289127390813863950) (lf 8523735119) (lf 8523735119))) (node (node (lf 113811198697611) (lf 3416479) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959233624260750) (lf 9150611976940543574062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 84669039869978) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131109) (lf 7305658338692754096160) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410071) (lf 16107233392) (lf 3825410071) (lf 3825410071)) (node (lf 140200551866543) (lf 138554572243056) (lf 140200551866543) (lf 140200551866543)) (node (lf 17181687968) (lf 846777891659677752) (lf 17181687968) (lf 17181687968)) (node (lf 1153060609606910140) (lf 104465416552496) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 122608365592731) (lf 1080981565829988357) (lf 122608365592731) (lf 122608365592731)) (node (lf 13490512069) (lf 9372026971011221946454) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 7674566187574735667212) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326229) (lf 1153049060572987452) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598041) (lf 3391835) (lf 598041) (lf 598041)) (node (lf 11745452171) (lf 1035945572643422294) (lf 11745452171) (lf 11745452171)) (node (lf 132505178595533) (lf 1022405086275698708) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992464) (lf 6125039690877872898070) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436088337) (lf 131950455947269) (lf 5436088337) (lf 5436088337)) (node (lf 3691405347) (lf 113262180548666) (lf 3691405347) (lf 3691405347)) (node (lf 51133398212635) (lf 891800693793931296) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986798679) (lf 8191201133424225517600) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707987) (lf 113254932594693) (lf 50031738707987) (lf 50031738707987)) (node (lf 1441184869865881632) (lf 1035947767908483126) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 107598382910851810972958756) (lf 891816086956720188) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 9445881521099734106302) (lf 1153049059767681072) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1319065) (lf 1135032459483644004) (lf 1319065) (lf 1319065)) (node (lf 13893197963) (lf 9372063008604333998182) (lf 13893197963) (lf 13893197963)) (node (lf 892971) (lf 1153030365653811212) (lf 892971) (lf 892971)) (node (lf 3178789) (lf 1153035867104346182) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548871) (lf 3408183) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 1080959578684653614) (lf 1368103) (lf 1368103)) (node (lf 936861435992506508) (lf 738667311346778124) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056363) (lf 6789194530728616263694) (lf 2056363) (lf 2056363))) (node (node (lf 11476770955) (lf 3228009) (lf 11476770955) (lf 11476770955)) (node (lf 1062946280492531852) (lf 117659421818926) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14430134467) (lf 828744801452490774) (lf 14430134467) (lf 14430134467)) (node (lf 958563) (lf 7674737329858134196246) (lf 958563) (lf 958563))) (node (node (lf 12013707411) (lf 837765197262700590) (lf 12013707411) (lf 12013707411)) (node (lf 16644513960) (lf 126457662455886) (lf 16644513960) (lf 16644513960)) (node (lf 69825364418639) (lf 1022425978070679588) (lf 69825364418639) (lf 69825364418639)) (node (lf 141303956283577) (lf 1153024869706203172) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10403094669) (lf 963882476215304197) (lf 10403094669) (lf 10403094669)) (node (lf 1630279) (lf 9371972922318135263308) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 999907975571947590) (lf 135805189808295) (lf 135805189808295)) (node (lf 3449251) (lf 936849883469054008) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 3195205) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 117658348077110) (lf 7046766631) (lf 7046766631)) (node (lf 114912858300615) (lf 124803965714444) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941733) (lf 891790797451083790) (lf 1941733) (lf 1941733))) (node (node (lf 13758472331) (lf 3424627) (lf 13758472331) (lf 13758472331)) (node (lf 97318524477583) (lf 8855355985369596788782) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232775720983) (lf 738675007928172570) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 6789194537325686030362) (lf 2023651) (lf 2023651))) (node (node (lf 10256777027746147745798) (lf 13825531982) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227824150620029098) (lf 138553095848026) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699612319) (lf 140754334040102) (lf 140202699612319) (lf 140202699612319)) (node (lf 2056411) (lf 999890383050342438) (lf 2056411) (lf 2056411))) (node (node (lf 122606352326811) (lf 1035941173053407310) (lf 122606352326811) (lf 122606352326811)) (node (lf 8486466157489704943750) (lf 9372026966613175435342) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807456308923179341512744) (lf 140753059471464) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326221) (lf 1044939579771912252) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 1035940075085283404) (lf 15637881001) (lf 15637881001)) (node (lf 8781650092566125297806) (lf 846754801915494414) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114734831) (lf 675621313871790100) (lf 17114734831) (lf 17114734831))) (node (node (lf 7600842263877932630150) (lf 3539325) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703087) (lf 12482723894) (lf 7583703087) (lf 7583703087)) (node (lf 1108003719927611542) (lf 738678306463055904) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2040053) (lf 8191147090228696973344) (lf 2040053) (lf 2040053))) (node (node (lf 5972893717) (lf 16644104312) (lf 5972893717) (lf 5972893717)) (node (lf 139650796044462) (lf 139654889193596) (lf 139650796044462) (lf 139650796044462)) (node (lf 827491) (lf 891813887933464632) (lf 827491) (lf 827491)) (node (lf 1720444884832141422) (lf 7305793455477668479024) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 122608365592719) (lf 1144031961552699397) (lf 122608365592719) (lf 122608365592719)) (node (lf 15638012101) (lf 9298194960918998990938) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803273) (lf 792710506137124876) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277079) (lf 140751448555600) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253511) (lf 3195229) (lf 1253511) (lf 1253511)) (node (lf 12685025451) (lf 1026940572411920474) (lf 12685025451) (lf 12685025451)) (node (lf 132505178595473) (lf 828743701940862996) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312604388730732592) (lf 8560009908611962896406) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879456911) (lf 10604306486) (lf 11879456911) (lf 11879456911)) (node (lf 102266595197074) (lf 126456320278586) (lf 102266595197074) (lf 102266595197074)) (node (lf 104576584816600607743361050) (lf 124805307891744) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712130791) (lf 104464342777888) (lf 16712130791) (lf 16712130791))) (node (node (lf 1270064576834265098) (lf 125351036895237) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 13624713411) (lf 8043708259921224646714) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 1044938474623098940) (lf 128108474179749) (lf 128108474179749)) (node (lf 141304359002361) (lf 846777891189915704) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 2886000675) (lf 1117019160485757030) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 137998642208788) (lf 1679437) (lf 1679437)) (node (lf 811083) (lf 8191020979543525720078) (lf 811083) (lf 811083)) (node (lf 3309861) (lf 140750776631366) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 13691502668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062963875027648652) (lf 792710506875322380) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584194661) (lf 1153018271159943182) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624270987) (lf 3359083) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 131953073193006) (lf 1433647) (lf 1433647)) (node (lf 14161584277) (lf 124807321665558) (lf 14161584277) (lf 14161584277)) (node (lf 974931) (lf 8560181045397803286550) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 927837189810274350) (lf 14161207443) (lf 14161207443)) (node (lf 136351858360472) (lf 139651802185806) (lf 136351858360472) (lf 136351858360472)) (node (lf 17114587355) (lf 90166598008868) (lf 17114587355) (lf 17114587355)) (node (lf 9445854497302812360888) (lf 8560081975002093977638) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684894357) (lf 1026932874287022156) (lf 12684894357) (lf 12684894357)) (node (lf 98531217785703672605851654) (lf 8486466157483194499150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 140754334302278) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3383707) (lf 101161244491832) (lf 3383707) (lf 3383707)))) (node (node (node (lf 303109) (lf 3162439) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 138549069316150) (lf 3825606697) (lf 3825606697)) (node (lf 131405666967751) (lf 666610816820346894) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 1153030365788028942) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 8486466139891008454702) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511432038939215151174) (lf 828747000475746330) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056403) (lf 855785094605373466) (lf 2056403) (lf 2056403))) (node (node (lf 711652314142883974) (lf 14630469639) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224227823600260169882) (lf 136354743648356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699514015) (lf 1022420481317765168) (lf 140202699514015) (lf 140202699514015)) (node (lf 68726792364093) (lf 8191183127821809025072) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 105014166282383) (lf 1117005966346223694) (lf 105014166282383) (lf 105014166282383)) (node (lf 5973286983) (lf 9371927891819419615318) (lf 5973286983) (lf 5973286983)) (node (lf 136904835916005) (lf 1152999579327774732) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260687) (lf 8191246184813662093372) (lf 3260687) (lf 3260687)))) (node (node (node (lf 335879) (lf 3424599) (lf 335879) (lf 335879)) (node (lf 3959775243) (lf 963883580558852174) (lf 3959775243) (lf 3959775243)) (node (lf 62127843434573) (lf 1022431474152505358) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 855785094202720276) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973581) (lf 3441023) (lf 1140973581) (lf 1140973581)) (node (lf 11879702697) (lf 14630469686) (lf 11879702697) (lf 11879702697)) (node (lf 1549287205854838808) (lf 792721501991600160) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2023543) (lf 7305739403486046912544) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 16912539772) (lf 10268893333) (lf 10268893333)) (node (lf 1144019321196232862) (lf 1116994970222805046) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876195) (lf 999900278990553144) (lf 1876195) (lf 1876195)) (node (lf 141304358953183) (lf 1153030368069730352) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8191210140627843104910) (lf 1080983764853276679) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 6107537483) (lf 9371981942711529554020) (lf 6107537483) (lf 6107537483)) (node (lf 8855486620552901755048) (lf 8560117989505461846028) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3244315) (lf 140752388079710) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1384593) (lf 3514795) (lf 1384593) (lf 1384593)) (node (lf 12685025445) (lf 1144034162723766362) (lf 12685025445) (lf 12685025445)) (node (lf 14027432081) (lf 81370504953876) (lf 14027432081) (lf 14027432081)) (node (lf 132507057856689) (lf 7305739397988488773654) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14026940557) (lf 113260301967438) (lf 14026940557) (lf 14026940557)) (node (lf 11437512781245968695334) (lf 139650460008506) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1126021967331868826) (lf 1044923081460310048) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16577781975) (lf 8560172043696106668064) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698143899) (lf 138547525812278) (lf 14698143899) (lf 14698143899)) (node (lf 14161633475) (lf 8855401027962940342330) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 124807858864198) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 17249067249) (lf 891817192172601400) (lf 17249067249) (lf 17249067249))) (node (node (lf 12013838499) (lf 1135039056553410672) (lf 12013838499) (lf 12013838499)) (node (lf 51132458639373) (lf 138001326563388) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958125) (lf 7674521152677973508110) (lf 1958125) (lf 1958125)) (node (lf 3227943) (lf 1153043563685855302) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 15302115428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523106831) (lf 846753702403866636) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 7674674275065304383502) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 11142328842871013457958) (lf 927837185984872494) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 16376283284) (lf 82470016581654) (lf 16376283284) (lf 16376283284)) (node (lf 679987) (lf 1044917583902081046) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 1026916381612605486) (lf 1220629) (lf 1220629)) (node (lf 11585104750433446281258) (lf 131955757547606) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14967038111) (lf 846767996055027750) (lf 14967038111) (lf 14967038111)) (node (lf 1153058410180968632) (lf 104464745463846) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 87971266199692) (lf 1080976069815566412) (lf 87971266199692) (lf 87971266199692)) (node (lf 118211393167559) (lf 8412697195586731589710) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500755045) (lf 124809468690520) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260681) (lf 999900278654992440) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1351813) (lf 3375437) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 981886983952089146) (lf 11879653543) (lf 11879653543)) (node (lf 131405666967695) (lf 720654012348891150) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210991) (lf 999877188910776334) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961593105863866925062) (lf 3187075) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8781505959783715651750) (lf 8855419035764380090414) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118211661586583) (lf 882790196004290586) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 1153024869035114522) (lf 1728691) (lf 1728691))) (node (node (lf 963857191810515078) (lf 15301927012) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091067) (lf 136354877866086) (lf 16980091067) (lf 16980091067)) (node (lf 17248805025) (lf 96763667775536) (lf 17248805025) (lf 17248805025)) (node (lf 14020088513050138345532) (lf 1153024870511509552) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 105014032031895) (lf 1144027564110495822) (lf 105014032031895) (lf 105014032031895)) (node (lf 7047028805) (lf 9298194958719975735382) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404841) (lf 6493974566855176880140) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195157) (lf 140750105542716) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204817) (lf 3277145) (lf 204817) (lf 204817)) (node (lf 1532075) (lf 1135020366399242318) (lf 1532075) (lf 1532075)) (node (lf 101553901283135817486237712) (lf 140754333843470) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040714415) (lf 1153024868632461332) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214731789) (lf 10604306437) (lf 2214731789) (lf 2214731789)) (node (lf 16174686353) (lf 16643981366) (lf 16174686353) (lf 16174686353)) (node (lf 1549304248486395928) (lf 846764697520144416) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 8121147447) (lf 8191183119025716002848) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416393365) (lf 17046757502) (lf 12416393365) (lf 12416393365)) (node (lf 3825606689) (lf 1035945568885194806) (lf 3825606689) (lf 3825606689)) (node (lf 1876069) (lf 140752723574840) (lf 1876069) (lf 1876069)) (node (lf 141304358756543) (lf 999895880608481328) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10805829785) (lf 1144034161180262490) (lf 10805829785) (lf 10805829785)) (node (lf 14698520779) (lf 9372063007504822370404) (lf 14698520779) (lf 14698520779)) (node (lf 909421) (lf 1153029266142167052) (lf 909421) (lf 909421)) (node (lf 3244321) (lf 936857580050448454) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646761) (lf 3457381) (lf 1646761) (lf 1646761)) (node (lf 15906349233) (lf 1135033560538775654) (lf 15906349233) (lf 15906349233)) (node (lf 8855378520966094717072) (lf 140754333892628) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419117745) (lf 1153022669743390742) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7674638256168252850316) (lf 126454441500774) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515577) (lf 125358016593996) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 1022408385884373028) (lf 68725718605901) (lf 68725718605901)) (node (lf 13872496543863466164312) (lf 8560181050895361425440) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14698111115) (lf 963872580610506757) (lf 14698111115) (lf 14698111115)) (node (lf 11953940559313576148996) (lf 9298140900131284402234) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 17181925566) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 17249018097) (lf 999903583229689912) (lf 17249018097) (lf 17249018097))) (node (node (lf 8338730055520019054755) (lf 1144052852877934716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939107644646129676) (lf 666609717308719116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941675) (lf 5903651735997144842254) (lf 1941675) (lf 1941675)) (node (lf 3359023) (lf 999913472794525776) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 286725) (lf 3260721) (lf 17180622936) (lf 286725)) (node (lf 15369281699) (lf 963865988372807726) (lf 15369281699) (lf 15369281699)) (node (lf 114912724033677) (lf 1022401787203895308) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 7674566188674247294990) (lf 1859787) (lf 1859787))) (node (node (lf 2885902347) (lf 3539303) (lf 2885902347) (lf 2885902347)) (node (lf 15906349197) (lf 102266258800686) (lf 15906349197) (lf 15906349197)) (node (lf 1728707) (lf 747680008159674390) (lf 1728707) (lf 1728707)) (node (lf 9445818464106941382832) (lf 1153024868766679062) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5570256915) (lf 139648581034110) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136281) (lf 139651667968076) (lf 66524279136281) (lf 66524279136281)) (node (lf 52232909938767) (lf 104464611303460) (lf 52232909938767) (lf 52232909938767)) (node (lf 141303956299961) (lf 140748226527264) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10805797013) (lf 1144016568994218042) (lf 10805797013) (lf 10805797013)) (node (lf 15369576645) (lf 8486529206778466173004) (lf 15369576645) (lf 15369576645)) (node (lf 128108608413863) (lf 140754334285892) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260675) (lf 8191246182614638837816) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3522881) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 17046945918) (lf 2751782949) (lf 2751782949)) (node (lf 100949364581849158054887438) (lf 882782499422896140) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1974509) (lf 104463134851086) (lf 1974509) (lf 1974509))) (node (node (lf 9731940491) (lf 3506545) (lf 9731940491) (lf 9731940491)) (node (lf 105015240155307) (lf 1080959575597170734) (lf 105015240155307) (lf 105015240155307)) (node (lf 48934106587207) (lf 140754333909014) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007251) (lf 6789122479731647971354) (lf 2007251) (lf 2007251))) (node (node (lf 1253525) (lf 12483354682) (lf 1253525) (lf 1253525)) (node (lf 103916399583387) (lf 126458467762266) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245099679) (lf 124805710544934) (lf 122610245099679) (lf 122610245099679)) (node (lf 1007675) (lf 1153030367398641702) (lf 1007675) (lf 1007675))) (node (node (lf 88521357615255) (lf 963883579015348302) (lf 88521357615255) (lf 88521357615255)) (node (lf 8486430125394151096454) (lf 9298194954321929224270) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 17181925468) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244301) (lf 1153049060304551992) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3440975) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 1144016570537721914) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092566125297862) (lf 792711606386950158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735087) (lf 1153043559927758862) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198828687) (lf 3441021) (lf 113811198828687) (lf 113811198828687)) (node (lf 1450033) (lf 8855473078959908634670) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951430) (lf 1044919782925426714) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566565) (lf 747685504979615776) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972893719) (lf 16643981317) (lf 5972893719) (lf 5972893719)) (node (lf 140200551866527) (lf 139654083887216) (lf 140200551866527) (lf 140200551866527)) (node (lf 140752388227232) (lf 1022420481854636088) (lf 140752388227232) (lf 140752388227232)) (node (lf 1139548161054703804) (lf 999903582692818992) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 105014031999119) (lf 1080981567373705302) (lf 105014031999119) (lf 105014031999119)) (node (lf 14027399367) (lf 9372081014206750490710) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388457) (lf 720652912099065868) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162391) (lf 108864402587718) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598057) (lf 3473755) (lf 598057) (lf 598057)) (node (lf 12550758563) (lf 1080981568917209174) (lf 12550758563) (lf 12550758563)) (node (lf 14027448521) (lf 738671709393289236) (lf 14027448521) (lf 14027448521)) (node (lf 13577312605488510992432) (lf 6493974572352735019030) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5436219409) (lf 95668115922990) (lf 5436219409) (lf 5436219409)) (node (lf 11289668611578869858322) (lf 117660227125306) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 104576584825608357357961290) (lf 1022425977802244128) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986798647) (lf 1153024869437767712) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270046982567772170) (lf 113258757996598) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1597507) (lf 1117019159478976566) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 936852083230507068) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9445881521099733975230) (lf 855787295641927736) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319057) (lf 1144039658134208517) (lf 1319057) (lf 1319057)) (node (lf 14698504387) (lf 9372081023002843512934) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 1153035863212032012) (lf 909411) (lf 909411)) (node (lf 3195173) (lf 108857825886278) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 1135002774213197870) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707800064226900869260) (lf 1022407284762116108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1663147) (lf 6936768483318561112078) (lf 1663147) (lf 1663147))) (node (node (lf 13624254603) (lf 3260777) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877965000844) (lf 119858445107246) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14430134419) (lf 1022418280549646358) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 891795195497594902) (lf 958547) (lf 958547))) (node (node (lf 14161191059) (lf 918829986595848197) (lf 14161191059) (lf 14161191059)) (node (lf 16644513944) (lf 131955220676686) (lf 16644513944) (lf 16644513944)) (node (lf 1576329145188302934) (lf 1022431475628900388) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 136905641238713) (lf 140750240383012) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12684845205) (lf 963882479503720524) (lf 12684845205) (lf 12684845205)) (node (lf 56630687883331) (lf 8855473095452583051340) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394310) (lf 1022439174492110918) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3482023) (lf 8191291218610912624696) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 119857371365430) (lf 3288670245) (lf 3288670245)) (node (lf 122609573945547) (lf 1044912086344032268) (lf 122609573945547) (lf 122609573945547)) (node (lf 16980484301) (lf 891790797719519246) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187981) (lf 3473779) (lf 1187981) (lf 1187981)) (node (lf 131403519221927) (lf 8486430111093989425198) (lf 131403519221927) (lf 131403519221927)) (node (lf 48934106488855) (lf 1022407285701640218) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 855780696558796826) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044238889312262) (lf 14362001413) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9224227824150620029082) (lf 139652607492186) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699579599) (lf 828759095103651888) (lf 140202699579599) (lf 140202699579599)) (node (lf 2056379) (lf 1153043561538371622) (lf 2056379) (lf 2056379))) (node (node (lf 88521357582479) (lf 1080977167783411717) (lf 88521357582479) (lf 88521357582479)) (node (lf 1646665) (lf 9372081009808703979598) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 5903597691702104670220) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162383) (lf 140750240579644) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1368199) (lf 3244369) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 1080976071359070284) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 1022420479036063758) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194319) (lf 6789122476433113088020) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842271574581174406) (lf 3359103) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7583703081) (lf 13690830902) (lf 7583703081) (lf 7583703081)) (node (lf 1108007568553853078) (lf 1022407286104293408) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549861) (lf 1153018272367902752) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825475609) (lf 16912449541) (lf 3825475609) (lf 3825475609)) (node (lf 139650796044446) (lf 927843783054671926) (lf 139650796044446) (lf 139650796044446)) (node (lf 843875) (lf 1022425979412856888) (lf 843875) (lf 843875)) (node (lf 1720444884832141406) (lf 8560172052492199690288) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 7010483411371519295630) (lf 1144031962157006934) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 15638077641) (lf 9372026973210245202010) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803241) (lf 1153018271025725452) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326231) (lf 17181425752) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384583) (lf 3342685) (lf 1384583) (lf 1384583)) (node (lf 11879669901) (lf 1035947771666677850) (lf 11879669901) (lf 11879669901)) (node (lf 14027432137) (lf 846758100450377748) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074449) (lf 7305658333195195957270) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14026940559) (lf 102265185689658) (lf 14026940559) (lf 14026940559)) (node (lf 31339772796967) (lf 131953878499386) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825607806998102042) (lf 87967574753312) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130775) (lf 104464342810656) (lf 16712130775) (lf 16712130775))) (node (node (lf 10671579283) (lf 125351036895239) (lf 10671579283) (lf 10671579283)) (node (lf 14161584323) (lf 8855364999165921312826) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 140750105632828) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 17249067261) (lf 8191201146618365050936) (lf 17249067261) (lf 17249067261))) (node (node (lf 3422871587) (lf 1135033558995271782) (lf 3422871587) (lf 3422871587)) (node (lf 51132727140421) (lf 137999715950628) (lf 51132727140421) (lf 51132727140421)) (node (lf 811051) (lf 5903633721598635327502) (lf 811051) (lf 811051)) (node (lf 3326245) (lf 999907975236386886) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 127005338443943) (lf 13825720398) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 1022413881831981068) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 6936804512115580141582) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476885643) (lf 3391851) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349391) (lf 136351119769646) (lf 26941189349391) (lf 26941189349391)) (node (lf 16443285653) (lf 882787996981035030) (lf 16443285653) (lf 16443285653)) (node (lf 974899) (lf 1153030366324899862) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 963865983540641799) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 119861129461846) (lf 1531963) (lf 1531963)) (node (lf 14967070879) (lf 1044959919126413348) (lf 14967070879) (lf 14967070879)) (node (lf 1153058410315284664) (lf 1153018272770555942) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684894349) (lf 1035940073541779532) (lf 12684894349) (lf 12684894349)) (node (lf 98531217821732469624815622) (lf 8855401038958056620110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 124808529117264) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178761) (lf 999900278654959672) (lf 3178761) (lf 3178761)))) (node (node (node (lf 565253) (lf 3211591) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 139648580960310) (lf 7046832169) (lf 7046832169)) (node (lf 114912858267791) (lf 675618016075104270) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211047) (lf 936826793993306126) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961448974183116652550) (lf 3424633) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015105872015) (lf 8855401021365870575662) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215151126) (lf 1022418280818081818) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056371) (lf 828747000005984282) (lf 2056371) (lf 2056371))) (node (node (lf 7895918115861830975622) (lf 14630838362) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 138553766936676) (lf 1548349) (lf 1548349)) (node (lf 9371950412022486253726) (lf 882802290632196144) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14020088513050675347548) (lf 8560118009296671146032) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 122606352326799) (lf 1135020364117164039) (lf 122606352326799) (lf 122606352326799)) (node (lf 7047028807) (lf 8855464093750886432854) (lf 7047028807) (lf 7047028807)) (node (lf 128108608659657) (lf 6051198665889813790732) (lf 128108608659657) (lf 128108608659657)) (node (lf 3293455) (lf 1153030368875036732) (lf 3293455) (lf 3293455)))) (node (node (node (lf 139269) (lf 3178841) (lf 139269) (lf 139269)) (node (lf 10994520702000933650442) (lf 981897979068366926) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62127843418185) (lf 124804099932174) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911023) (lf 828743701202665492) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731791) (lf 3473791) (lf 2214731791) (lf 2214731791)) (node (lf 11879702673) (lf 15301640246) (lf 11879702673) (lf 11879702673)) (node (lf 1549304248486510616) (lf 1022413883174158368) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8523817079) (lf 7674674284960909033504) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805780631) (lf 17046683653) (lf 10805780631) (lf 10805780631)) (node (lf 4094107697) (lf 1026933971449659446) (lf 4094107697) (lf 4094107697)) (node (lf 1892579) (lf 1044936275599843384) (lf 1892579) (lf 1892579)) (node (lf 141304358953151) (lf 1153035865627951152) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8191210140627843072142) (lf 1080983766396960858) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 6107553867) (lf 9298240002412830916708) (lf 6107553867) (lf 6107553867)) (node (lf 9150634525732254580904) (lf 1153022669072302092) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3277083) (lf 140753059168360) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1646737) (lf 3375461) (lf 1646737) (lf 1646737)) (node (lf 11879620749) (lf 1080989265498603620) (lf 11879620749) (lf 11879620749)) (node (lf 132505178579089) (lf 999880487781253140) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419347153) (lf 828744800714293270) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11879587985) (lf 117658348478550) (lf 11879587985) (lf 11879587985)) (node (lf 11437512781245968695318) (lf 113263388508236) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1126021967331803290) (lf 1044959918857977888) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2039929) (lf 1153029267484344352) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 139647037456438) (lf 12550627475) (lf 12550627475)) (node (lf 8338874188302428700867) (lf 9150548933142830039098) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 12751495256) (lf 1892455) (lf 1892455)) (node (lf 141304224751857) (lf 936853188446388280) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11476983971) (lf 1144046255204073477) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114947140) (lf 16845881443) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941731) (lf 8191029986742780477454) (lf 1941731) (lf 1941731)) (node (lf 3309863) (lf 1153049061244076102) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 15436333158) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 52232238784527) (lf 1022420478901846028) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501005) (lf 8191183109130111352846) (lf 8389501005) (lf 8389501005))) (node (node (lf 1206973497100812292) (lf 3408241) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11142328842871013457934) (lf 963865983540707374) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 134154513055892) (lf 124804636803094) (lf 134154513055892) (lf 134154513055892)) (node (lf 111830139851395718072385586) (lf 140747555405846) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1243006692703223812) (lf 1116988374160179246) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11585104750433446281242) (lf 136353804124246) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 17114587343) (lf 1022420480646676518) (lf 17114587343) (lf 17114587343)) (node (lf 2056315) (lf 999903582021730342) (lf 2056315) (lf 2056315))) (node (node (lf 103364831690900) (lf 1117004866834595916) (lf 103364831690900) (lf 103364831690900)) (node (lf 118211393151171) (lf 8486484171881704013902) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642343) (lf 127550328954968) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293449) (lf 1044936275599786040) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3391821) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 1026922980225876026) (lf 12416524455) (lf 12416524455)) (node (lf 122609439695047) (lf 1022405085873045518) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735143) (lf 1044913185855569934) (lf 8523735143) (lf 8523735143))) (node (node (lf 96217938927759) (lf 3219847) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781442908838841073806) (lf 9298140893534214635566) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653068487) (lf 1022431474957811738) (lf 135804653068487) (lf 135804653068487)) (node (lf 9224480056518695862450) (lf 891797394520850458) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 15435874309) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 138553901154406) (lf 16980091067) (lf 16980091067)) (node (lf 17248690337) (lf 1044931877553332272) (lf 17248690337) (lf 17248690337)) (node (lf 114852565098911132447113276) (lf 891817191635730480) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122606218076311) (lf 981902375571374166) (lf 122606218076311) (lf 122606218076311)) (node (lf 5973352521) (lf 9371981935014948159574) (lf 5973352521) (lf 5973352521)) (node (lf 136904835915977) (lf 6789122472035066576908) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227925) (lf 999902477678247996) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335889) (lf 3293529) (lf 335889) (lf 335889)) (node (lf 1400971) (lf 1144027565653999694) (lf 1400971) (lf 1400971)) (node (lf 12396716465226540187664) (lf 675621314609987604) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9372026984762097385646) (lf 1153029266679037972) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3288473613) (lf 1105925) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026295952) (lf 16912449590) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1794139) (lf 1022420480244023328) (lf 1794139) (lf 1794139)) (node (lf 8523800679) (lf 8560118000500578123808) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416458905) (lf 102263641554998) (lf 12416458905) (lf 12416458905)) (node (lf 175925887434800) (lf 1080981565829988406) (lf 175925887434800) (lf 175925887434800)) (node (lf 57731139018789) (lf 104466221916220) (lf 57731139018789) (lf 57731139018789)) (node (lf 140204310388927) (lf 140749300269104) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805829777) (lf 1080989262411497477) (lf 10805829777) (lf 10805829777)) (node (lf 13758980235) (lf 9298240003512342544486) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 891789697939456012) (lf 893027) (lf 893027)) (node (lf 3277089) (lf 936857580318883910) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7379454317793767374980) (lf 3359079) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15906250893) (lf 1135039058096914544) (lf 15906250893) (lf 15906250893)) (node (lf 1728595) (lf 693636812631130134) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 7305757412386998288406) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1204243) (lf 131951999639664) (lf 1204243) (lf 1204243)) (node (lf 3825655849) (lf 126457528238156) (lf 3825655849) (lf 3825655849)) (node (lf 191321265094732) (lf 792723701014855716) (lf 191321265094732) (lf 191321265094732)) (node (lf 13872496543863466164280) (lf 936836689329520672) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698373275) (lf 963872583899070522) (lf 14698373275) (lf 14698373275)) (node (lf 11953940561512800755716) (lf 9298239979323086733370) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563297027211302) (lf 891820485003231300) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 1157564759124410608) (lf 1044939579503476792) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 1351717) (lf 11678236718) (lf 1351717) (lf 1351717)) (node (lf 114912724082885) (lf 1022398488668962828) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958115) (lf 6493974567954688507918) (lf 1958115) (lf 1958115)) (node (lf 3408175) (lf 140751447752784) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 140752387293276) (lf 548869)) (node (lf 15369314469) (lf 981880386882322478) (lf 15369314469) (lf 15369314469)) (node (lf 130306155323533) (lf 720652912837263372) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 7674593210272011567118) (lf 1859755) (lf 1859755))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 846773498378748044) (lf 112161863598126) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1728659) (lf 1022408384944848918) (lf 1728659) (lf 1728659)) (node (lf 9445818463007429755056) (lf 104463671722006) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10134659219) (lf 11678048302) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 119860592590926) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451415) (lf 882795693562429476) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905775456441) (lf 1153043561135718432) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805797005) (lf 927853678659469317) (lf 10805797005) (lf 10805797005)) (node (lf 15369609413) (lf 8855464088253328293964) (lf 15369609413) (lf 15369609413)) (node (lf 135805726941351) (lf 1022431477910601798) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293443) (lf 8560181064089500958776) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 102265185058870) (lf 3288670247) (lf 3288670247)) (node (lf 100949364644900102929465358) (lf 1022425976460066828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 140750240202766) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155211) (lf 3359091) (lf 1155211) (lf 1155211)) (node (lf 97318524510351) (lf 7896044228741662457902) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106587159) (lf 720660609418657818) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007219) (lf 8191075029336124031002) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 13690830853) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 131956025983066) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612367) (lf 1044959919260631078) (lf 140202699612367) (lf 140202699612367)) (node (lf 2072827) (lf 1153035864956862502) (lf 2072827) (lf 2072827))) (node (node (lf 88521357615247) (lf 981897977524863054) (lf 88521357615247) (lf 88521357615247)) (node (lf 8486466154191170060422) (lf 9371981930616901648462) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 140752387334238) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260685) (lf 936853188714823740) (lf 3260685) (lf 3260685)))) (node (node (node (lf 581639) (lf 3457359) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 927853684028194892) (lf 12416589993) (lf 12416589993)) (node (lf 8191291231262545068174) (lf 828740403405979662) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 1153049057485979662) (lf 7449731119) (lf 7449731119))) (node (node (lf 6420178585566483398790) (lf 3473789) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288719401) (lf 9150620984139798331438) (lf 3288719401) (lf 3288719401)) (node (lf 999917328870719638) (lf 1044959918455324698) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980582645) (lf 7305703374689027883040) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214797333) (lf 16644087928) (lf 2214797333) (lf 2214797333)) (node (lf 140200551768223) (lf 138555109113976) (lf 140200551768223) (lf 140200551768223)) (node (lf 140752388227232) (lf 124807321944120) (lf 140752388227232) (lf 140752388227232)) (node (lf 2089087) (lf 1044939578966605872) (lf 2089087) (lf 2089087))) (node (node (lf 122606218043535) (lf 1117010364392734806) (lf 122606218043535) (lf 122606218043535)) (node (lf 15638012103) (lf 8486529214475047567450) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 6789194529629104635916) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211543) (lf 1044943977952641094) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79791760605869320014184452) (lf 3490139) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 1135024764445753430) (lf 12550758539) (lf 12550758539)) (node (lf 16174948559) (lf 747678908648046612) (lf 16174948559) (lf 16174948559)) (node (lf 13577312605488510795824) (lf 6789122477532624715798) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731956877) (lf 1294341) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 119859250413626) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357961242) (lf 1022431475360464928) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986667575) (lf 891817190561988640) (lf 7986667575) (lf 7986667575))) (node (node (lf 1270064574753816586) (lf 117656804573238) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4765294659) (lf 1135033558256894006) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 103360737509436) (lf 130307766132933) (lf 130307766132933)) (node (lf 9445881521099197104318) (lf 7231970454783723536440) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1335331) (lf 1144039658738401380) (lf 1335331) (lf 1335331)) (node (lf 14698504331) (lf 9298276037806919712880) (lf 14698504331) (lf 14698504331)) (node (lf 909387) (lf 1044912086343942156) (lf 909387) (lf 909387)) (node (lf 3227941) (lf 999907975236354118) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3473719) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1294390) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062963875027697804) (lf 747674510601535500) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9224444023323630321834) (lf 855780695753490446) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403045515) (lf 3309929) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877562298508) (lf 125356003328046) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14698569923) (lf 846759199962005526) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 891795195766030358) (lf 958515) (lf 958515))) (node (node (lf 10403111059) (lf 918829990555516974) (lf 10403111059) (lf 10403111059)) (node (lf 136351858360472) (lf 136353267253326) (lf 136351858360472) (lf 136351858360472)) (node (lf 14967070935) (lf 90166597976100) (lf 14967070935) (lf 14967070935)) (node (lf 141303956185273) (lf 1153029267752779812) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12684845197) (lf 981896878013235276) (lf 12684845197) (lf 12684845197)) (node (lf 56630687948871) (lf 9372026965513663807564) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 1044959921408114758) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 8560226100085774745656) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106501) (lf 3260741) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 126454441230390) (lf 3825541157) (lf 3825541157)) (node (lf 114912858300559) (lf 1044959917515800588) (lf 114912858300559) (lf 114912858300559)) (node (lf 2072813) (lf 8191246159524894654478) (lf 2072813) (lf 2072813))) (node (node (lf 13758505101) (lf 3252619) (lf 13758505101) (lf 13758505101)) (node (lf 105015240155279) (lf 9371873826633658515502) (lf 105015240155279) (lf 105015240155279)) (node (lf 47834326425623) (lf 747682207182929946) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023603) (lf 1153018271965249562) (lf 2023603) (lf 2023603))) (node (node (lf 87421443301523) (lf 14362402902) (lf 87421443301523) (lf 87421443301523)) (node (lf 9224227824150619963546) (lf 126459138850916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122609976598687) (lf 1022418282294476848) (lf 122609976598687) (lf 122609976598687)) (node (lf 2072701) (lf 855785096081768496) (lf 2072701) (lf 2072701))) (node (node (lf 105014166282391) (lf 1080977169192976462) (lf 105014166282391) (lf 105014166282391)) (node (lf 4899528773) (lf 8855419057754612645974) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205487591464) (lf 6493893502061884063756) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211535) (lf 1153029269363392572) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1630343) (lf 3260753) (lf 1630343) (lf 1630343)) (node (lf 3959808043) (lf 1135019266887614540) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092016033906830) (lf 882783598934523918) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 720657310145576980) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842271574514024582) (lf 3383707) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583703057) (lf 13825065014) (lf 7583703057) (lf 7583703057)) (node (lf 9076798001593970114710) (lf 747685505717813280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072821) (lf 6936804522011184791584) (lf 2072821) (lf 2072821))) (node (node (lf 5972959257) (lf 16912523388) (lf 5972959257) (lf 5972959257)) (node (lf 1144019321196232862) (lf 963872580610506806) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 811075) (lf 101161714253880) (lf 811075) (lf 811075)) (node (lf 1720444884832075870) (lf 1153029268558086192) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 8191075032088930599054) (lf 1035947770123173978) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663051) (lf 9372081016405773746266) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 6936804511016068513804) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162395) (lf 122058542137436) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1646727) (lf 3162463) (lf 1646727) (lf 1646727)) (node (lf 12684976293) (lf 1080983767940464730) (lf 12684976293) (lf 12684976293)) (node (lf 132505178579145) (lf 882786897469407252) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 8191102048734865047574) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715085) (lf 112160789856261) (lf 10805715085) (lf 10805715085)) (node (lf 31339772698647) (lf 136351925076026) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245001371) (lf 124805307924512) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114783975) (lf 140750240350240) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579275) (lf 131950455947318) (lf 10671579275) (lf 10671579275)) (node (lf 13624729795) (lf 9298086856935755857978) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 140754334220348) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358969585) (lf 8560136028093227171896) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11208532131) (lf 1144040758115811430) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 138000521257008) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 6124994650483552600078) (lf 614443) (lf 614443)) (node (lf 3162407) (lf 140750776664134) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 14362591318) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535523139599) (lf 828739303894351884) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194637) (lf 855785093800067086) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624369291) (lf 3457387) (lf 13624369291) (lf 13624369291)) (node (lf 26941189316623) (lf 138550143057966) (lf 26941189316623) (lf 26941189316623)) (node (lf 16376283332) (lf 1022425977131155478) (lf 16376283332) (lf 16376283332)) (node (lf 811091) (lf 8191291199919214952470) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 963865986829303854) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 125358687682646) (lf 33539064487979) (lf 33539064487979)) (node (lf 14967038159) (lf 828753597545512998) (lf 14967038159) (lf 14967038159)) (node (lf 1121531563521933496) (lf 8560118003799113007142) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12684796045) (lf 1080976068271767557) (lf 12684796045) (lf 12684796045)) (node (lf 98531217821735768226848774) (lf 9150548944137946316878) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908841) (lf 1044959922079203408) (lf 1908841) (lf 1908841)) (node (lf 3211529) (lf 1044936275599753272) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155205) (lf 3260743) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 927843788423544890) (lf 7046897705) (lf 7046897705)) (node (lf 131406606508239) (lf 1022399588314824718) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523751535) (lf 8560226076996030562318) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961593089371192508422) (lf 3449251) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 131404458745999) (lf 9150548926545760272430) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511432038389123694614) (lf 846761398985261082) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 1153022670011826202) (lf 1859795) (lf 1859795))) (node (node (lf 963853893275631750) (lf 15301640197) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107771) (lf 139653278580836) (lf 8389107771) (lf 8389107771)) (node (lf 17248805073) (lf 891809489886953520) (lf 17248805073) (lf 17248805073)) (node (lf 14020088513050675347516) (lf 1153022671488221232) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 122608365609119) (lf 1135020364855738446) (lf 122608365609119) (lf 122608365609119)) (node (lf 5436416069) (lf 9150611998930776129622) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803303) (lf 8191020978444014092300) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326223) (lf 1153035866433257532) (lf 3326223) (lf 3326223)))) (node (node (node (lf 335877) (lf 3211609) (lf 335877) (lf 335877)) (node (lf 1433771) (lf 1035941174596911182) (lf 1433771) (lf 1433771)) (node (lf 62127843418129) (lf 1044959917650018318) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718415) (lf 828743701471100948) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473615) (lf 3506559) (lf 3288473615) (lf 3288473615)) (node (lf 16174686383) (lf 15435874358) (lf 16174686383) (lf 16174686383)) (node (lf 12691900403601495359512) (lf 828750299010629664) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147495) (lf 828750298272432160) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393367) (lf 17046741118) (lf 12416393367) (lf 12416393367)) (node (lf 4094107681) (lf 1035941170838618166) (lf 4094107681) (lf 4094107681)) (node (lf 1859779) (lf 1044959920468590648) (lf 1859779) (lf 1859779)) (node (lf 141304358887647) (lf 1044931877553242160) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1318945) (lf 1117012563415990362) (lf 1318945) (lf 1318945)) (node (lf 13893214411) (lf 9372026978707803340900) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579047833768) (lf 855787292689137676) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3178785) (lf 1153035866970128452) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384601) (lf 3391845) (lf 1384601) (lf 1384601)) (node (lf 15906250917) (lf 1135032461027147876) (lf 15906250917) (lf 15906250917)) (node (lf 16174948553) (lf 1044916484390543380) (lf 16174948553) (lf 16174948553)) (node (lf 141303419314385) (lf 8191183113528157863958) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14027071633) (lf 119857371365381) (lf 14027071633) (lf 14027071633)) (node (lf 11437512781245968597014) (lf 117661435084876) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1126020317460381850) (lf 140752723378208) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 66528306077785) (lf 7674737335355692335136) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698111123) (lf 918836587625283642) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 9298122885732774887482) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 16845881436) (lf 57731273252903) (lf 57731273252903)) (node (lf 17249050873) (lf 104465953390648) (lf 17249050873) (lf 17249050873))) (node (node (lf 12013854883) (lf 1135043454599921784) (lf 12013854883) (lf 12013854883)) (node (lf 100344827885064449117683724) (lf 639588119544446988) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056429) (lf 8559964868217642598414) (lf 2056429) (lf 2056429)) (node (lf 3326247) (lf 999913472794493008) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 1035923583082487942) (lf 16107421808) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 43435743043599) (lf 104463000690700) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177957) (lf 8560117990604973473806) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887797105876965343236) (lf 3441009) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11142328842871013425166) (lf 981880382318624814) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 134154513055892) (lf 1022439171270885398) (lf 134154513055892) (lf 134154513055892)) (node (lf 2023669) (lf 999881586957320214) (lf 2023669) (lf 2023669))) (node (node (lf 151734215417860) (lf 1135002772669693998) (lf 151734215417860) (lf 151734215417860)) (node (lf 11585104750433446215706) (lf 138552827412566) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 14966972575) (lf 124807321796646) (lf 14966972575) (lf 14966972575)) (node (lf 1024123) (lf 140750240399398) (lf 1024123) (lf 1024123))) (node (node (lf 103364831690892) (lf 1135019265344110668) (lf 103364831690892) (lf 103364831690892)) (node (lf 127007486173379) (lf 8855419053356566134862) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243913) (lf 127558583386200) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326217) (lf 140749837140024) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3440973) (lf 1105927) (lf 1105927)) (node (lf 15637749927) (lf 1080966175754420282) (lf 15637749927) (lf 15637749927)) (node (lf 113813078204559) (lf 738668410858405902) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927759) (lf 140747018534926) (lf 7449927759) (lf 7449927759))) (node (node (lf 96217938911371) (lf 3375485) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651726) (lf 8486529190285791756334) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609976533143) (lf 84669039837210) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 8560181047596826542106) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 15436144742) (lf 1677910037) (lf 1677910037)) (node (lf 2072765) (lf 139653412798566) (lf 2072765) (lf 2072765)) (node (lf 17181688016) (lf 1044959919931719728) (lf 17181688016) (lf 17181688016)) (node (lf 1153060609606975724) (lf 936853187909517360) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 105014032031887) (lf 1026938371845161046) (lf 105014032031887) (lf 105014032031887)) (node (lf 7047094345) (lf 9150666042126304673878) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915945) (lf 6936696424625011425292) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277077) (lf 140750105575484) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598033) (lf 3342681) (lf 598033) (lf 598033)) (node (lf 11745452195) (lf 981902377114878038) (lf 11745452195) (lf 11745452195)) (node (lf 12396716465226405969936) (lf 693635713119502356) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1974385) (lf 8191246162823429537812) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 112159246352389) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 17046683702) (lf 1466419) (lf 1466419)) (node (lf 52233044189211) (lf 124807321747488) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523800663) (lf 1153022670414479392) (lf 8523800663) (lf 8523800663))) (node (node (lf 828750302635278484) (lf 112155286749189) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 175925887434784) (lf 1117010363385823286) (lf 175925887434784) (lf 175925887434784)) (node (lf 107598678076773038304280644) (lf 124807321976892) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 140204310257855) (lf 8560289146082511536176) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1319071) (lf 1080989263955099748) (lf 1319071) (lf 1319071)) (node (lf 13893198019) (lf 9372026979807314968678) (lf 13893198019) (lf 13893198019)) (node (lf 1007725) (lf 8191246158425383026700) (lf 1007725) (lf 1007725)) (node (lf 3293473) (lf 8191291226307494019142) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1006739467) (lf 3408231) (lf 1006739467) (lf 1006739467)) (node (lf 12684927117) (lf 1144046257351671920) (lf 12684927117) (lf 12684927117)) (node (lf 6107619411) (lf 720658410395402262) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107210014896) (lf 846759199223808022) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1543675923) (lf 136350046150776) (lf 1543675923) (lf 1543675923)) (node (lf 3825655833) (lf 131955086458956) (lf 3825655833) (lf 3825655833)) (node (lf 191323345494106) (lf 828752498033885220) (lf 191323345494106) (lf 191323345494106)) (node (lf 13872496543863466033208) (lf 999887084515426336) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 120409073901723) (lf 981886982408585274) (lf 120409073901723) (lf 120409073901723)) (node (lf 13758931139) (lf 9372026955618059157562) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777095) (lf 107758784020548) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162371) (lf 140750240546872) (lf 3162371) (lf 3162371))) (node (node (lf 1315073083908046852) (lf 95668115259438) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 114912724082829) (lf 675616916563476492) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056431) (lf 6789122473134578204686) (lf 2056431) (lf 2056431)) (node (lf 3457327) (lf 8560289163674697580624) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p28960 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218a868d02511a5433e3498748a19b155c2ac802ca197122429284f8a19342743a450c78dbe142c3a450c5918e21064518840a187114422550c18c22185c30783d7160142fe33290bd9182230c44e50bba02a226a85cc481099542de3189072a16b0f4c390901ca15b0cf43a2501d91a21e2443188cd0f2622fc27d87350d1a13927a2c6371e7b1c843a54e0f82fa2c0427d8b28902b03141308341057d20062a9862b20e50a8628185090a162ca458e817f20390a562f98295047242b45a3823b0c060a8430e8b010eaf02c4145441fa12e2332150c5f30bfa0a5411f8239215a2d1c3ab82a11692427438f823b0c66180c3a588cd0f2622fc20f87368eaf1afc362856f16650a868568b47052a08e411d807b00e618cc30185f30416252c32b864b0cb219445878b41152a2cec30a8adb0442008c01580cb074a0a8457787570f1b0d1451047578c962d0432c8a950cae2c3c1658e0f1e7a10847a487571e890a86372871f049e0b84150831b083f0cd414442a18a9a205440c87890f1a1ff443f8897054215f420f85f08f231e4440050ad8be6180c14a833f1de542ae32d8b0ea1430d54179508f8c9a2c3c3258b490a1242b45945025916e22022c3c24f05350a56105908f03de161c5948295152a085c32d864f0cb22c3c5a4850916822cec36e854d0c661d24469878b110215ec2cc8b330da24092186c30d0be122561c7857c852b0a4c14a8b491296194410f42958b0e2ca4391820b213a0a542818509161e194c3268b3b16820b2c3ffc54d0c6618043a588cd11a623543c9878b0f1a226c44087ff0afa0a6c14f838b0bc602cc22384510ccd0a56847909d0b0e2ca439181ef0c66082c14a8b0f0c9a2d0485588950bde4282855c2930c0617cc14490a5851e03c416e509d8dc22b6a44ac3350b0e2ca4391908f03de18cc30185f304160ce4577824f0ea2234446a87890f1a205444a87ff06360a6c34c82c50be20cfc1458b470162187458042958526252c14a8b410c92087a14ac58716521c8c84781ef0c66082c56d86e10ea2233446a87930f1a226c3ff8847213a093c577829508a62c0419c86030be61626058828e852b18cc14a4587a14a2cec2c485870caa194c3288a95161e2d2485590b38a2a2882858c2e106350a562f185ef0cce0a5421350aba156142c58e8489098942ae56d86e10e4218cc3a888d10f1220542418adb0c0217fc27c816121562bbc857c17f144142ae12782e10641429685286e515b540962fe85f3204942962ba908f03de17f42f990af214a2ccc85585d707961b442b950a5a14a2d1c8578b410a9a423c0f7863304161664362857b10fa1e4c44d88bf0c2a1c7c31986030be61cdc3328335058a0a22855d08f03de17f42f986d10add42962a6908f03ee07bc319820b215615ec2cb90a5166616648578b40a14b17f42f990a4a15f15d44a5864f043d42ae440878b11a642aa856c64d161e192c5a486010bfe140c2858b1d091213c2855c6330c0217fc2fe85f309061b3c35e84f10e7e1d4c2818b490e931c843a450258ade40942b950a988a2198a847c94b211d429e367873ea14b1b342b750a3832e126a850c75111aa1e343ff909ca13f093c84ec2cb0535426e0b88332a133218484bc8cf117d424e390875121260a7a84ac8a30ffd424e3ff88a311a9424606780cd004201c409a508f8432195410e508d809a086432a9060a11722643cd458186d20e92156c04d0b020ab410d5089807608e40f78208a10f013411d82a9043142163dd816b917a1f620b4c48909e504360b5800d02d1042e086810b0d79420e1e2843308f5420635786bb098941fe29d85390d053bde77b8ef907623bf277bc3b3077a3bda83ec03902b601f283dc585078e41aa83cc5550b12183a83bc04f06de0f5c1d15075a0e6183c39581829de708ec11c82889de33bc477d83af1de53bc61da83bb1de110f621e836f074541ce396825b0c1d419e12b9066a0d701348355071809a08f403e506f869219641a644ef89de183a836c2570c620f6c307506b843a00ac1d35069897a12e435e50678caa0af2832c04f078e01f2831c3cd0e1e19dc2eb47e5917a1f92830c239009a07bc10e505f809a08ec10f4833917620ca82ec5430a7e078c0f2905b88da01f282cc1df0a42150a82bc3cd00f94156828873d20a722fc3c98813114e0c6c2f6869ca0a317742f1869d063622ac45b8816a067120c39585112065413e4678812a09b1c8417086e1064240b43a5504b8f122342824c6bb09f1411e3938744a08b1c9c19f8744a087074415781cea083154c2b6503f890613ca81ec72b07b613da81dc7210c860f543a4869309c940e646c8361104b1e4441250378c5e1d1281ac73b0bc60c6a291c72b0912148c819c3e109e140c61f084f8a05f154c1c38572a0531c848148793117e409c40a878911a21d343a786890bb61cda813c31d0d1e409a816c8d12057230c40a50298e42204c466831d0d2a1d32813c31f0bc61cda812c3cb0bad408e390886110c61e4c3c488bf11a21cd42ed8748a043096c197501f8f5a22ec424501d891213e280dc5f111a20c36461889486170c3403b830aa0331b0430e8736a02f208480ac8cf1199404e3678744a02305f4807c4f70d760cc2806c48309ed402e27b848f092200b22e8c36f0755173e2e7807b0ba1) (ReplayFast.packedGroup 6 0x2ca47de8b0107b2183c15b849706fe00b40548098a1570f3c1ea90ab0c1d432619e90eb2191434e2cc8664a1933c1c54a82610e5a434c19750118e5a404281bc2470625403e2318448a017145c58e4f079e0e28827e9c3cb00f9369e1ed900c8e8b1cb46d38331201e0b9c17487449e0f05fc322872115b61b843a888d10f12218c783829502fe147c28a851b161e2ca458e83d508fe1392783c17f0c8a1c8456d86e10ea223443c48863052a1cb428f85150a362c3c5948b1d07aa11fc27681610672096c1978331036e1a9c0cf80b1160213ec81b8b468f9f22ec3e74ec1a116019a6d3c72d0c1a0994133900a8d9f1c8487642959e0e180c87586cf16920a5451046cf82fe3c1c31990c91e3a2ca40bf862d200e43ac76084e11b4e3c1c30186cf168e1c8c39688d10f1222a419c8fc106621cc416f909d0d393c1e78390d31fa53c1e7838fd38c5a05fc7e94f07a2122d2454a86450d9e2d1c78e8b290e4618b40bf910d06162b6c7d18f1b1f7a233458087931136077c2a28f0708a211c41ad8b410c2a199a886d10906a1442e23f84b4a21318b4396878d0ecd441e357832a912f18dc3a446cf867a1b3a2f8c8970be1441632587608d9f18b436751038c9e0aea78ec17d1e39440637887608c5b18b4594817d0c5a3c7459448c18f12230281fc4530ccd3c76396903e8c5b3c745a4862d02c21c8c0bf872d04b60ce419886a705ce0ba456d8f1b206e252c4a38b471f7a2c0405883d90efa40763128471081d3ef639183d30c3a4072795c72d0c66190c3228b0f152a0f5c130860e9e3b18b40b0894b128e1db45a38f1d09f62c04396825b067218c419783310eb21ae417382e907b2183a78ec773168218b40b09101152a0b2c0bf872d1296096c14a8339065e0cc417382e915b60c2c7ad90871f7a3e6c7958f0305de078c78e51018e5a09841a186590ed21abc199462d867218b287fc0c5089543f61c384089d4f1cbc3be462d8e5a18b45a3862f202518b675390fd0c5a075c39784fb0efa2c042388540a1fb075c0bf87730eda43e45a390fd04b63ef427d8b0101621624146824105ba11cc2a04fbd9f7a0d5c1858f9aa1fb05fc3b68b47061618c458084fb1f7a0d5c7cd50fb8d4e1aec24d50f98e5a09841a1865906561abc3b450f7858a0b2c54a8261067243d631890ce9d4f05fc510817103be3a9a879c8d10f12218c466879310ea13ec580872302fe0cd4398873304b602c42c4840f082607f41e78377070e13b459986970ac943c612d8339219f02c41464861919e2182316c17f0c5a2d1c7548723169242b44308793117e43b42ed87350d121d32856c72309d2139c2f390ce8c5b1c8c0bf872d0eda1de45a48b410c6e43b4468878910c613a41e98b010c5a42b2876c17f0e9d432e390874ea1370cf4367c72d0d9e1d02840cf1b15b54126321874ea063192c3b34f1d82663a7a78dc6e10e993aa638f88cd11a21e4c3c488bf10c613a427385e10d1a1cd23ffc48109911e2e087813a852b05fc396834506661abc0c08adb052a19643288a951676083478e43e7890a121c01641818e5a0d143b4417f84b605fc0c08b490a061cb451083450ed21abc84d417f87ce2c740c08b490a061cb43008657161e14145948a2102fe0d14824833287cf0f9c51044cd8e6a1b144008b3287cf06045a486f10a061cb41a287690c020a5432c8651152a2cec1f38adb041a1aec0c08b49068a140c396817109f23aa459484df1e350f9e0c08b490e5a0d1484d418194421cb41f381812135131e26686ad098d15f632282a18e421b843a541819296251c17382e9054206048778b290a122c3a150c72d0afa2c3c1508a208afb1aec2be8b1d05d20b9c281894b128e1e2c016839d21011e2e28186bb07ce28842be8b1d15b61ae44a580c10ffe1e2c54a48158c9a183a3ffc2e70cb6205422782c304760e8410e457d8a061cb428390ed09f22ca21f3c5030e5a43ac1f386af0d760b9c1748adb0afa2c742858507161e40c4594457d94420d0454a86450dc21c84281894b128e432c5948509161e43bc3ff838b07422cec2a6820d0afa43443a547ff8dc21c8426781c5089e194c32687fea1df0f8c1ef802ca1971cb40c090caa1db141c857d0af165143ae0b88a20a1b71c8439a90c1883e423e39086dd0c7a1d2a3c5c6e10c8a1c84281872d0e96233446987930f16226c44090c1211e194c3ffcb4116760b2c10687fea183436c860844d07160e8459d90e58a9a15f2860c45108ce2d0486082cb0ccd436e105820d21d62cea1f3c72d066228841a08a9515b60cd432286e107ce2c3c39085030e9623343c988bf20662ca487290daa1d70e843798594a1cb439427d8b0121d3077c873c4610a81439639c873b0d8a185430e8b3316822c042a9864d09230f5c85b43e78a061cb4284850b165205a458e418187ca0f9c281872d1296251c0c0802d092213ca871c3430ec5438611f82390add437e2aa85590435437680d874891271e4c44985f090cf17c445f88cf11251e3e3c78866a1b70cf45a350ad8d9e42b286cc61d21af13ec81dc5090e42435c39a88bf0f262184466903aa1af14241ea86430e421a2434687492096139286ac8c310c51d161f38744a1a70d045104181812e06043a2c3e500590cee315872d06761b343a243d987ba0f64016504ba096)) (q (ReplayFast.packedGroup 6 0x22ec63dc7d703b121666cc86a10d52444467c80e30dea368c1de814f08ba2134457885909b5136635086a9216640842e685ff08c61a0c80991110b6e197c37a84151b3233e407187151b460ef40a784d9075243b46c980eb008e01f483e815718f6443c65244d99b32368c1de84150d661aa425184d910b222bc426845f1b0a43b426580eb1b4b055c03e4d858b0236141f68da4a2270aa410d5111a1921c52887c0ff095a136409590f390aa1f1645d87c4a1c7204c43250c982ba4322809c5ff0c1201240278449202643b487148a9918622a434e50ed9b32364c20d8c5aa1c71acc025804f0d52132c4d28da3095a364a809c04b19491eee20d84ad1349118e81085cd216619e423187bb0d521a8438a86b320fa126a3cdc79b00cd34ae0ec90f30f911eee6d18d410d661aa430585ff00960124026804f194a316c69582bd1b26132c14b84ad122d1c7642b86b1917a1eea231c6b12042118c33c859701ee1c726d4c3b909b51c766a0871d19f135ee033809d1a43433c3cb471d8d8a18642a5871d0d661a8424b83770abe21e445b88c506b21cda3d1c0ff0255118e35486a108c61c520b5c16b0f45332623c807c979f0b8456e480d85ea234c2adc8b71019118e81085ff21da1a0c2db85cd0d6242cc8888d2100d604f40ae815b02ae438c809821d0056118c5e78cc888c7156c35986a108c6443a664d0e320261cb43948d7b069a36a40e18cc8a22317fc87684790d052f3e35986a90a0613245e7510f87121272690c60b0bfe01f48388049057a3482455c8b711561a72664c2931af60ad46648cf8a21b22bc42c4cc99a82316c66480e12213010404181d9016a1f5c883c8bb0f5943de42c90f3915e1f6a809c7290d661aa430585ff0e5a0af415d834d039603142648da9179f1cac3948bb1179e2eb42828bc4976343cc8098bb0a1e7141c2858ba0a1c71ca439690e2a1db1ca439682d721c70d2c6bd4d218e521cb41a589ed123e34844b950dd9096433e45e87a2a19303d403e4d21841a348285ac337124942ce35486a10b961c42858c0f700f942be056828c8d631ac439690211ade170459a85c118630cdc57446b18d621aa4350871497171f943cb46b1a042172c12586b1171630c2855c6b30d42126a3cdc79b023a22643df50a78766428e26d908b80ce422c42d4c318bfe1a0c359860b0d42125c24d815b007a065c1458209005600741c4847500f92e2e35986a121461ac481086791b320b142db82fb066a1824618840f171542068408798a13b0ef40a784db08be426e42c9081915e21325c5cb8b07e236925c5c729170a2e2c80b908ea0431aa435087108fcf22bc3f346b18d6217fc35085c10cfe09cc2b75017a02e0d72809c5091731403616b864f057d383e0a181510969128639390128933126435284a0919b0dc41b48496912b05c4429c3392041207617482e707b11e36394865921c51e2639486ef0ca21d8a266c7251e350a5639390a682ff05fc266833915dd05fe2668aef052a2d240bf85fb0bee17cc3c691070ec51d3e45b88528e97120c27844cd899a18bc5a346118c6e141c36f90dc89f3209c40e44cd899a13e45a48521144113e626685030c562ccc362862516821c94308863709f21d2446688cf117e0cdc39b44f98c4a2d0431b84cd0a0618c458087250c221b7c58e874f216a143c59444cd8c622c0439284f9169213343c488bf119e23343128b410c6e1d2a266c4fb099a120c59444f9866e13e2441c80f1027228c44144f98c622c040bf85f70be61d8435684cd15b60b848808b1d0da618ac59986c50e4a18442fc873d20aa22fc23f88cf1652204c70784f8899b17e42fb84fb09e22ca20bfc17f0c4a2d020bfc4cd201a233446788bf02fe2d2444a8b29052a2bbc3178b4709f61e22806c17f169218dc390874ba13a1d2a805c8cd10263c1e390874b0d2a0c6a44ac4830bf217dc85984f082ff05fc594851302fe2ca424188949c1f058418e48958bf217dc2784793a09e22fa316c2c5057505fe0bf8aef0c5a1db45a38789118a22fc45b88cf1156204c19b8a210a421e4c56d88638e4a42c23c9c5ed049e2a54315834716661b1439285f70be61da436986f115b62c74170847f0d391e2639286110e6a1b143158b328c5b1db43168b4682ff1d447838b47165205fc316c4fb099b18c4580417f8bf21d445a3871f1e0e2ca40bf862d0c2217cc3c48b0f07aa146458e847f099a426427247898a3a18b23a8c29516921db484d46cf8a9a225214ac29510c61e24468872102fe420214ad0c9168e1c8414a817f21562c043a886cf0bce190c58787931c1e2ca4272847f2015383e3a886cf0c862c3c14a852914411e4e27d851116511d468558b010f261d442fc90c9168e05fc3968fbd201a2ca23c9d0c9168e05fc0b08e0f0f2542b636e863d0e91383e8648b471c1e42ae31887509e57181435b84f69e0f42cc14a4947871e15e23a8c3390ea11e4e8578ea921591d46876816121922d1c7838a9504c21c840bf872d1296251c0ba817d02f22ca486690ab09d213b427d868d0d262c0479590cf0ea223343c9889b117e43ca867c61516820b5c86750f3a1922d1c27d8b010e421cdc879845108e22d0487b8666a1db43245a38f07152a0984390817f0e5a252c4a3832f06621a9c35c86bb05ce0ba456d8f1b0e8a) (ReplayFast.packedGroup 6 0xb0412f821ca2db09841955167a2ce13a28b5c08f019d40d631490349d8b3b142bb8f00a2d318042785167a1321cf28b2c48322c70e1c24b51618f021eba8afc7c50f0945763689040a2b70e1c24086d1092d43f623083d70c5243f28acc08f0191455e32c91558dd21d828a9c23f057545461ed84f0a29f0f843a0514d8cb243828a5c6590ecd452630e8734a0a318a482851478d8244f630e84fb2226426439a513b81da0332892c65721c1444e23f84fb07a61392864c6570a3a1d8284ec2490ba5424e1ea84e4a123043c099505587a613a2828c6d1206b0e1c8205027898e13142468132a02709242eb4f1b8e9e12ca4a3c0eb0199111e3008446919f0da41d348c38efe1e1245ec02f20251846390861091771c7c82a48b78e3e40d245ac049228d22be32290928bbf177c82848ad8e3e409a453c0e32139228e37189469143153489e48998e5644923d1c0430f4521662a6885891230134889488f848e4322273c72109cd22360ab83089117012c84845898c62162243ec7211e350c7e392831e8abf152c2af45798a9a15e2100c033040107fe01981fe86f300d41bc437b806a0dea050c02f01410276017809c813f00bc04f40a3805e028a095c043025504b6021812c8253010c09440b5808202d205cc041017102de02080b68177010405d4211808a0842109c0450425083e022820e823f00c408f437d806a0df208ec03102390e4e0238392872b011c1ca4391808e0e421cbc047072d1d36390874c8af715342bd483d918620f243bc8c310ed1e76467879c90f3233c43e425591320952009c899002520be44c882e8fd322643f447a791321e9a439c8991119201644c88048f6722643d9484f9132213a41bc899106d1e0e4578782905b22bc4454827915e20b23f9c8af0fe51f2645787c88f7b22bc3de4811904e2042421c873108517c645185f090e3228c450486f916e22d2436c8b710f1207e40f886c9063207c418486b903e224242fc81f10bd214640f88509073207c41c482b90e2223a403c871100d1fd643887f48fd721c43f54781917a1e02404c8bd10d51fe645e882a8fa322f43e8477f91761dfa3f7c8bb10dd1e7e45d87ee8d3b22b434e479d914e1a72172c80905c909563fc825480cf1e7c03347978f3a019a3cac79700cd1e163ca806680271e1400947878f0e004a3c1c78300251e063c08012a20b07f42b250498e42412218dc72506350c863928320863b1c9418e47358e3e1cd239ec71f0e791cee38f873aa0331c7c80c44e98e4613a2276c72309d9139639184e489d71c8c27545618a9615822b1c54b0ac515962a58564a1e3013c89d446b8c4a11aa6d1c7291b4536662aa8d988e4f18c487844638e4e118a429c72d10a522563968894a01b095c80650318e5240c2880c729220943863949100855b08ec156508d84724232863c55321c1160602785808f17012c3c5507b8c86431a0b4c72b02d110f6027843ca0c708fc83d47698496418a10cc04d0431086e026821a843b013410e4221809a08821d3c04f074d0eae02783aa874b013c1d243a3809e0e8a1d4c04f0751174602785d08ecb1ca43b247638e521d8a3b3c7290ecd1d8639487608e971ca43b4421f809a087a27ac72b09e913ce39584f286671cb419944f18e5613c227bc72b09ed1d06395874a8b2b1c9c3a041fb8ab207ea1bac55706e9032e02480ca819f012406745938aaa165209ac04b026904de02581368277012c09d4139809604e2066c0490199031e02480c6819301240644133809604ca2b7c5530add15c62a985708b2315542c9458f8aaa16422c6c5550b1d08262aa858c807700ec1044389807a0e22195c72d06550cb6396832c865f1cb419743318e5a0cc22b9c5530ae51d0e39387428e7f1c9c39f5137809244da899c71f2265369e3958da69dcf00ec773456d8c3e15b2795c72b1e55437e02690de8eff1dfc0095147818e02448a2c0930c1d0dc61d3855706e21af28a1c60704ce099435e848b8916123401651418c0e181404c90cca27f3b947b8835b1e7544f631e857aa26f03b42179136a27710ac1b783a4a2731a8c3558710a26f024c06451358092013415e51338e461c945bd51318d921704388512f809e131a896c54b0a9a2f42235c2db08d544ae36e86df177544a671382971e3d449e376871b8d961c5238cc7190d3e1c6a1f1c3e301820262892c6cb09061af2773c06d003a0822700cee71c02106c77451238d961c42235c64d08d61a0a890d01510e9447e2a686410dca08342bd500b8e3e402a88ec6c50c321cde38f8736a2371934233844ca233093c43147398e3e1ce284bc26b0c1d139e23f850709cd402e39b90972015211e4518846a22f141c3a45115919620941ae50c18e3e430439b510f8c1a1042876c2eb0d7942ce01c803d093142063018682a043425440c47fb919e1fea693c2251a4d34866908066a027019c69080a29b47192c3b14d998c92163a6c9d04f1041220632684670cf915b62a9856c908b220445b88448adb1b242e0856c88c7118c35986a11b2521ee451887a9b2700e401e849c8f5b010445d87ad016d216631e85788f3322bc3cc80668fc321440ec881f0fc11366840806688c7136485990210b9a17fc23186832026197c42c4b8b80ce2e2c0ff4d8590f222dc4624cf980fe010405b8ca58f5a))) (q (q (ReplayFast.packedGroup 6 0x17cc2fd82be8b1720dc42d41f7808e01147198e0903ee16142c58c5b0e220114704830f1c42011c71981f70b0a391c9758e3e98b7011c71980451c1207dc2c28e470d960c3c71092ed1c7d12ee315904083ef011470480471c66316c62c92e9043a009c0fb92ef097641ac09b52ef808e38cc0228e0925d238fc36586d1061e38849768e47078e1752976c6cb25d71be44a452e99c7e0114704823d1c4208fc72386f90e322522261c82f10b512ee25d84c30d794b9e709835b1c4141ae03c807720d54b963628a8e84cb0b9c132832aa323164c8c88208a5c715cc1229040a5c318c414752a18d864a8296fc0e923014b761ed84f4a5b711fc2765299a53222c296cc4ed0f1e235c83d4687a3421d22342c6870be61a1296bc62308e219f2451c54d11454b560aa8134a5a74264275517d8e6a45f437d52d182ae04e2967c54d0b3a1bf48c288a2a59b21e445f52cb918e21c433143a187421bcc26251178dbe445a964c62b05194b1e27c88d91e7940be368902ea58b143c0b452c38a1e4542401c23501ba027416890cf10054b0679e85e906354afe37e886f113d4af632590e0a577144c3b052b98d5a121438892b787960e22783c6371e0d4ad62d98716a5670e3c83d850b11aa4ac64238422a55f049c17a4d939b260d72956c3870ad94aae2cb90508c230f4c30852a98eda0a52953c1ef04314a96125831084cf1aec946826706614a7694e88d490ef21dc44e52a3a44a234a950c5a10abd4a7e80a8f3ca53b21c4332529b8d5a1c5a94cd0150e914a5e85d8748a20b0ddc8825295a176198a949c5cd241342cc03e5077874e0e8c83b9208a52304dc947c11302221af241cc011001a106c05b839110721eda940d2810f0910362f986010819104e2e991d70bb1102e20985f908151f8607187e108b14a36173826506614a2e1d78367023a49ac1bc52898aee0842943c205250b18ac2b752838fb60762187c157047a0c3a1cbc57704220e5c3fbc8390fed4a063e28128889b159c2018388888f111c226527f8ca21d2a403c797100e0b4292dd25b0fc549f61bc927b90621eaa900c077240149e6935811ca4ef0b7412382490e3149d6241817309e549ce1e383a8a4e31a7c356849aa4df19641a38766a4db17cc300840ea3cb18c48f2526b90621f0a934c14b2499499e2cc8bb8a4cb020c3d65263876a1e62930c07b05b9497e2fc860d0511497621a80ca8d3b204c34e525b8f3e084208ac1150d79496607f811ca48f03fc923525783e600ea2b4c569007549562b585d8a4a708043d4c7eb0f5149463d2809ca49f480c08e524d82020472925c05f00ca0a5c03f8211013e433c3f85249886212fc1d152478f461f1c358811ca48b003404f524380c60194100923d023d4906109923f8f3e1f8a91ec7eb0f8148ee17781e9042548de03f9236a473433c3d75237816e48dc3d747d38206059c09587c90fa548de867809ea46b021c07380c89e0f1c9491a85f11032235478352358d221a64919cf3d246340b418d522f84b645cc19c82e7051a0a3c916c241007548ae87792089fa700f47e9522987ae46a2913c34b018a0d32912c86f0df946d628391b4a447176c79e52218db61b645b0479d8f3a22c26c2cd850abd487e34a831aa43b020c05b4d97877a365a22dc22508b5486e6c48d250aee367a90cc1570621122e24584c8a42f1b7484790d110b1485635786bb0991484e08c802ca423093c14e48cf8786233a8bac6dd211e45d426cc86f11a507fe0f481fe865b0cc426c832ca41f0b1415e520d82aa04e2905c0e901994826329860ea40f08c47605205865a0cbc35786030ec5480e3d387bea40301c416e51ff8daa1d328fec161066147ee42d84d6a3f3187439d51f7821e04d28fac25b06720caa8f9c8d71192432c3a685db0d121cd28f8c6030665476636a91d8a3df17bc19051ed8dae22aa8f5c5e30e7947a612b828ca3cf095c15f51e584ae183a8f1c6e90e21478632c83430e95477e12082dca3bb0c0437f51dba1de183a8ecc735083e1d328a1d14306614676364919ca3af1bac2c948838dca083488f888305e53aa6754874ca3ab1e7445f51d38f321ec28e8c60d0519473e170831ca39b126c24c91cb8da20e228e4c4810935471e0ae8310a38b12b47f651c386fe125a8b9c33922e53bfe29e8efe85030a0430751c182aa04ca8dfc62b0ae51d160be8744a37b0f6c8d451bb8c5e41128dcc25b06551366130835088b7136422d51b78f1e235c3a651b58daa1b04811517f824a45fa8d9c8d111821cd28d8c6190d8a1cd2048c091019d099e13383e6a35f1bcc1d0848109894676375919ca35b0f6c3a050358b6640d28d5c6ef0ca21d828d4c6310162103a811d02309ca17842f38735083e1d228d3c185093546962cb838b041146762d982090b2217cc32a90c7233a08628d1c483092d468620f8736a33f1954104519d83de15ba8cdc36907451e4e39b87930639466632886ef0b26082411f85d8a32f07942a451958902125a8c9c4810d79464611f8218a31f056c184518d8712125a8c5c82706f9409e86a84e487370e6c813518986f220c403351878d86157a8c2c8791161460e45488d0a303023c063517f820e04ca8bec8c1116545ee087917982ae04ca8bbc24b0ba545d6361859b0df945ce12d8330a2e3091c184516f857e) (ReplayFast.packedGroup 6 0x4f929dac3b9276943de0a790f6a0d30f0c8345085828e42121b8c04f06e14b1e37092c6904f0f0441353a98c2a4ea2695c1031a55413636a904ca6b3036c9ac53f38282076241cc0d910714ace32192b2a7e318dc15053d187664f421bcc3c106f14fbe0a4811ea163012c85853ed829249329c4c0d927114d1e06c9346a69303649a4533d828a4cf29f5c14126154bce31292f2a797051c08e523781a648da944c22b25113bfe29b8efea3c71dc48f14495848a12529c3c3c727954de61229386889b0f34226457f878e15fa2b4c2450ad13fde1ee8ff6a4ab091492a534b87964d2a950c23f26f110fe1f0843e83ff08940ff46cd8c264a82313c6270d994c8e2fa9322a65f070499748a38c7e228a924c3c5249140d63649034a2cb1b448b248a18dba22823d1c13f0f45216636e8858912308ec44853e98ef20b02953c239254d07de02081f6a633039c98c527f8dde49fa8cdc3c3233543c61e290f088c717dc231508d83de42322c0c3c30b014f9e32d80c505854b1e9638862a037153480d908ea36746cc150481d87b220740ba8330a7cb468415053e386021bf29f0c2d723d11dbe374876e83bb07740ed807ca7bf413c18d44e98a1213a29eed04b0e914f6e2ed85e324654f6636086fca7af19542c744d5879a19e412485d889a3134403184d48ae31b442b853d590e6216a9bdc3c508620ea224ac3cb26f5124e24984950d794f4e0dc91590cb646028acc1b922b1162e2c584d2a7a312a420c8390a79f010c0a287988abb08ac2ae81e904014f36364856ea79716141d253c981da10e49e3c1c122b14f1632d8448a70f15ac01d4827846e05443cc437982a24e1a005c035104e1e640058378a78703ac8c053c18c06183422753bfa19e4e329dec297264d4eee32f847aa77317cc3018288a0af03b406540978492415a04ac097012a183a2bfc57f08660e929dbc41524390fd630e83d309f60fd2858c15521614ed626183788edf1dbc88053b38cb20d1c3b153b1a2e641cc9d7c17902ea43329d6c3d107e94eae85e8666a7530b2c33253a78d4a1ab438a53a58aae155435b86ab098a29a61e283a494bb29a452e850514e50b06310829485730b0430182b8a74718ec14e53a18a9a18d4449539f91a240ac8e7539d840a07ea9cdd0cd0d960da435e82e700594e66463939790f615929cac0e922b1413636086869fef02ac12e80989fcf093c8264e3b9c763fdc20d8fe6a72719241045259827e4962834d06923354e4625f8134a69f187c2b743978192031c20a8293072d045e1d1934f074d045608b8114a71f0fc49c6c07f271940be314902ea71b034c04f538b82d6027a9c4c083268d4bee0e392faa70f1be426d5385878a10d41d15383888206d491a53819d821f740ec443ba46a44dc21d537f887203b4064527d87de49f49b842918dea0c2a143c2870bf60a429bec7d903b14dee2b585d48987130c2694835872a20d41bd53798b0a08729bbc3c508620e8a9bac3c7074d4dce25d803aa6e3037c1f7809ea6df06c409c536d834a04ca9b5c0df07e2027a9b4c081013d4d7e0a3935e8a5b1bc429693409a570504695812aa6cf092c03e5365890613da9b1c23d061147de0d291f6a6c301fc06980b6a6bf03fc8425359a19e1fe49ac4905890613ca481c905120601f29aec6570ecd4d6e258932ca6b30fcc1bc800f013d498e0239262802f005c00d807ca6af07cc1754015802a006403e535587e6027a9a9c36b07114d4612b9200a69f194c2c6534d828e4932045c08b011a183a9a5c56b07114d2620e80b6a68f106c05b479b80621e6a9a2c03102960ef43cd52f98c4a4be29a1c03701de01f2217c42f087710ec30748358ff220d29a0c6570e95449636087368a5314b489244438c3e220221fc52909e10ace21f84430c1d0a9e15382b30c1d4a2e080928aa67f06f48fb533d895a04aa99dc07700f216142eb52558796495287bc1d921ee134a99cc141020634ac094533782021c760a5811d0e3a134a99ac02501954cce22083a2a663092c121856ea65f11048ac532d827e491a842c1d9210a0472995c3c30882466a82bc0f920ad4ca601a83b91d814c9e04180b49baf37441ab8dd69a6712b46504d2f9a5e34cc1ad8d449a5f0d5c1ac8d2ea647181c99153258096043c866816f0265314e06a8c52a6470a3c5df828ca08b19846734d278c5e1a8c8224d158aa615545978b330b3a2cc267dccfb1a4e3452990c7bf02394c7e0738087018d4c7606d9267810202725dfc5530ab248b25dbc5530aaa2efc9338bb6a6374c4459d4cfb846208ac67d5319810e032a98bc7cb02554c56039807106254c4e03c807b062543ce09590f309a54c462cc8b40a61f2cc42cd8b38a61b034c760530b81b64c260409307813a05ae0b581d8a60b154c2ac8d8ca60705040955301808e010c64b52ff8d561adc2aa85570996132421883a49ab736ac6d086f91ab54bf62a98559048a00ea97dc43924694be616d8682a5ef20ac3cb52f587920e22979c2d9049619fa975c03925d5355e468902b063934fe6ab835b1a7d4bc62e5867c9b371e7c3c24d8d848600ea64fcd8d1b3612b464f52ef85ae19fa976c24b06114bae084808921994ba603c80770ba51b3619f86cd208d41ae0bd81770059391e31b86d51e7907de02181f71bf138fe84584d298b7)) (q (ReplayFast.packedGroup 6 0x501432d80c504ae0bcc410820b241e0d72168c30105e9094619a82e10db64fd443790250ab65374919880516220c04a02864305ea0bcc41092c71e7a0d741af825111a24ffc07082d0a9db095c32782d7057553ae27c88d910361e3c23f85070e92179c27654e989921bcc2c054e78c1a0af2a6ec6db0d82526a816c59d114520169f4833505c21b6c9fa886f204a156c91988050602501417a82f310420d741af814101c240b42f482511e7a2344168d02b05a2473a816c863258e13e431b863d11b240b42664805a7d20cd417086db27ea21bc812855b2466537446888d9205620948e7886304a20c049ff835d06be0bd417980e105a3040c0ec82270fae1f743e2879f100a0844168859d10b24cf4380525b83d2496c100502d8a062ce48168b270a0e46bc58d54e58902533aa71c0c5057940b624183e12059538628a8904a9bf046c24d4ba99c8e3cf43218ba8a9bb391c79e86431619536e32185090e91526e170949aa9b3095c15e42778bf2180433f426984d209dc30754d78c92163a7f3c6451fcd5356054816f033d534ea358662a9a302a41ee840ea593096c96454cf8de61322a66c59d10b1532e0a98136a9934f6c8d054c78c4a19faa62c60105794f9631b93e4a98709649bc54c18c2a1cd29dcc24720f940b617084f109ee140c0b0902d0e994bce12193b925e552fe10688170ab60bca8d2c3d10cc6469421154bda51e04ea8f5d02b118247ac18d54bb82ae04da8d9c637236540b68168320843f08fc10f54b9841a0bdaa5bc59d0af152d636a8896a097412c88b52338c8a093c919546387aa518a78dcf1b11a552ce301828ca963191494f54af8c8a4132a56c61f2081488e9118734a583405482792c0a957189414650e58c7a4392a54c6130be1529e07480c8a77b035c9de452582e6149277ac3591de952967dd8fc30df23dc2292c52502d150260a99408a03718f480d54a386665286357874aa93f23248a4549d818a0ae2a4dd3db27ed46de28391b709cd52663228f3ca92f18dc30a91a0a92b412c84953f5902e234c96052618c9e4fd2836c07524c11d0e394865920d914c619e8742864b0c9430741818de214c40c0549384ae43d2a48c347268314cc9a0548fa86a1042a46c2570b1108263288208a8330b2ca0c547f8de21964a3f548b8a6649faa43c2cb290d522643791dca8ff14c4a3f54878c76199aa42c6f10989520e07488b4912b0d1444a54818cb251fe1a3874aa3bb1b6c8ee547d83de0a2aa3dc62328f30f6c20751ed8a9a47b2a3bc7bd109951d68b991f502e20d42a39c2352701414e180905b06ba165c16286808bbf0cdc38f82e10dce177c8298736a8e3413c2f643418a3e0d02a37c14f261551b629b91a88bdb17b434c831aa8d711442a05469877e4e0286ed0dd013d4a6e352929aa837165c1bb904086831184a0d432f86820cbaa33c6eb0411074e1a081d2853f0114020829ea8cb1a9c3578716a8c7191c2f851d3a43a05348e95461809a013c2c9545f8c1a0a2aa0ec635283951761e983f8a1bb437422c545b86721d126cdc1ef04350bde31a859d0dae15ea171c2f505ee0b8c0228d9b04214e2e04080db27153bb61ad8eeca8b3167436b86fca3a70efc8e954578c721992a2ac7f50f0d514e1f0851109e943b6014802b21d94eb622993aca8a3093c18f544f817a03eaa26c1730a2a13caa25c1df0a81512627585ef063d511e31c943ea88b196c1f0860ea887038c99c54418c261684331543f88a6198aa1ec8770cc54b7628a817325b918b6105862d06b9133e09384ce9b27093c1658d93063550ee32886ef0b1950e6053819ea86f14749a054358bf218341474be787ae2f9aa19c25f042e07eaa18c1830212068aa17c44b079e17c25c4c6170c262e22a16c46128570f5c20754298052060aa13c115030550963798d98a847062c147542186d60fa2a0fc0b1034540fe31c903ea81f0c04106940ea83b16743324f31968e0c0456e4eab9d563ccc26f8f3097cf11842254bd597ce2f542cd8bdc97c316845f04a3394f628cc1068a0c9e5f3d9479783591da1506e1eb90fea83318ec33254178dd61632a0ad41516913e5643c889a9c2338442108f509f073e5473a84b11f052f4e2ce8bd2a82b0c0456f54138a0a2f0aa08c0250191503e36b86350b3a15ec8c286fca81b102c207803d07b1074e28f80c503a543fe32d90fea04f445c23f8507204e2342a05c6250d05203e179829b212a203a09ac157026950260838134a29b14648a654078162077c0cf54058dc240548278f3d0bd2218a34ad11d117e413c80a86c50c321e4c18f86950bd23cf2a01c6190d8a1582a00c5a120b54ffe46c882511a6156c17f835f02820bd29d4c6d50d82208c41088c1202a488c39b448f8c764ea21f2c48f07ca13c29f1c3db016218c4208505b8db64f8a239c47320b54a7694e86d506aa4fea9fec25b05114fee2d092a3a546391a94ec6370c26391c2d0929ca7f31dc43748762a7ef0cdc39b88bf209e1b8443185e923414f7e45f85e927bd4fd612b86250c1d4b861e383a2a1a70b2c869522988c248a2961c489258548b631892e1245a0a3281cc645059640e4865516787a613ec8b352bfa57e19928d0d1a11e79332623b8cc8a527172c949522b8aaa48aa8a1c72d2285406e390901aa36718548d953e58c2a) (ReplayFast.packedGroup 6 0x4fda805d00b2aba1a3c918555d9e7a1a24805555b8c2a1cda30dc61b0d8a13ec39e48698f1e235c43484f9243d55662c9858d06de4b82aabd119041a408414d46cf8c7e1b3aa64c47f1155408e23f85070dbe408a274c3d509d10226044802ca7bf1a6c349868d066e4f6ca6493df0e6d54b62c9952d0b1944063b99100aaa30c0430985a12aa149060f4924103fd368e3b98da2a9e30cdca7855558b36228aa47c631291d554e3188756aaa30b2c31d92beaa9f1484a40554d8d3613b2aa5c8bf223950fe31c943ea7c319042bc53958c4a4f8287fc1a7272942a685490feaa930cdc8d05547917e40547235545a02a15f2a1fc5a1287d54a64389528a4bf0cdc5b54409a4be18c42045543866e447220fc41f2195487e865874d0bd2487a15fc2c5057d55061279462aa7f11c42a4553d8ee61484880553b8a3e111aa9cc5092091133e17c838b099d54de31b90caaa6b1664451553382c213b2a8cd519229154c683691ef81f211ea8c8c59923dd0e7e1cf9190aa5f1b84a4d552d878e09142ec552b866e1ce2339c6730c1d54a61aa86648e97180c3a551698d4a1a7c289916925754f7618093a906bd45f636b86150b3a45f2966c61505ee4b3439a44e78a0e4f742735527868a14843b24aaf8c7218ec55755258cbe1df25ecc59d0b322f62a91c6570889548616584b2aa3f1bb438b551d86fe4f8aa8dc4370c1d42be31290aea84f0254a135519a17a521aa8bc10f011e060aa8ac1250931544e8d68537237954462a484050931543e368838708164b8c239536788e20cbe058832ea55311c42054775879a4d9a39fc62f2551188631087750e7d543636f8896887f120c21f550b8a0a44f2a84c5072279541e058840aaa0b1dec89855038daa1d22a80c6d10add53fe1658360a53f4a7c44d54fb8de21ffa9bac44b07be4dd2a76c6e90e95527e03f80b48e7f1b1c39f53f5867209828afc62308e21a02197c387081509861308171065d2076318825b067216240588387040a207420850938f1e527a7b2c47f0a0a424a729c3b9077a0fd25e6d0f3000638fa4acc62327e90416a7686c1062a04141a582e10db61bd418083370bc653c44058823116653dc17a82f306be0d7482d814101c2089c1e0880706163d947298197031a37449f58eb2900f03fc3cd4105a9da1b04082865f0526094417086db06020cdca7885e31016208c45982f505e60d7482d8227078225641af814101c2255440345e3866e178a082d4fb29da1cbc18a86f50efa094418083370616356436082e10e4a1b6ca788f7f069a2f3430a87370f262314465855b10de22ac412895905ea416c082835f06ba129c0a285a70b524c0c16789cb22bd2f36360825124662f0c5e694fd88fe177aa7dd4ed29f61bd4397877d061609441808337090253c47b894fd0326065c0c68edf1baa51bc75b54fd89361b4459b54fb84a20cdc18086c10db64474462886f0dfa16845a254f18d82477445985e3a056230443185e30e6d4bce16c92f2a4b7089492d54458e56511241cc3b1107146be28b91aea1cb1b748724b898c2a2e228f1c6cb23c536360f98d8ca5030114940539b809e4e6a1cbc22b072d53be0ef851b0a8553b612894e3867e2d2a250c0730bb10cfe19f84a0a9bb166c5eb54bf85c252fc88c526f8a4249ba870c51921c1512e317829484131bbc10453f588e21a0a837c76120de1d9290bc079242d4af62ce859b1661485e038847aa3df18d4331503f81061f4a6a9c7731aa53f9e0b981ce9aa7146495e431b849e0c6a259c617207d094612884b2894318bc2504ba9841628324a7c3c11c7d20162ad93f48967201425984cd0a061b6c79e86431c8e253ca718ba929de119ca25494f900a1b6c2598f3d0c862c42259c4b304a318bc12884a0896712cc402c33729b91c061b483888def40ac86a91ee89673f9ca7d88d329da11fc283886f05c21b6c2ad830105ea288c0ef8953129e0bcc10586f506161d3c1288747062a354c35f86c3166a18ac2598701095a485c59e86f70b621df440285430a92072ca78834b012e419a37bcfa120823e1c28f919a8967082c36d86f50b2e1bdc259838b0aee2cf4a6b93d70efa0d2c4024d5394460c0443786db05c21c9482d91dd1156165c256854b1aa6352c59a851f233612ee36884baa9db2c7c7f3d4fb11a6156c36d82e106020bd4179812704160c043a386f5062a0c2ca7e88051ef21df4a768a971fce137c511851b1ef553f6240834d0696146c0ef8541098e13242a186a90d561bcc3be90f124c153ee5958483289a288a977c6250c9e4bba402c6f5100953e63268448a44718dc33148b1916622c446090152445458e3689162a21f443c87a51db8c9a476a879c14521e553de022804305f1506e331941b07ed53d6368849aa9e304940ce81c30a8547be8f784ec97bb07bc9bc4ba98db613348478ba929de141c5ee94f1178153ce1bb8564a9e3146c8d754ef899a423ca6d85030a0e299c52d91af14f5538e5959033162153863008410a92b119c28f8544a7ff05840e752c7a9b61424a4a523382e65382907c5170a7d283632d94e2900b0c2c1808f7e8c5b0f043cc4251866a0b8436d93f50ab6537491988050e8e0c54128920f069a283418094050cb6095c17988210c59483e128833505c21b6c9fa855b29ba48cc4028a970602)))) (q (q (q (ReplayFast.packedGroup 6 0x12c8a080fd020e04745fe4ef38d6e1a8c8d34d7982064cf46154cb98aa6155c1e583891972337635585530aaa1a8c29e84710b9e45dc38a4cb98aa6155c1e583890c0a46a25cec5530aaa2e72631c5530aae339c1e48c9f071230245d1c3eb246d2e7633c909c806f2e7401b8cee973b560c05984510f751ede10e8cfa806f0e2c05984510762560c3db80370f771eec0c895668f7718142a985f50aae103c1c4806f2ace00e60918038806f32a401b87ba9737197c2e947bb81b2302403f83f121b900de30285fd01661144224803d0bea1a8c0c790470f7626dc01b816d14b51eee65c8c810316318c30285fd0166114422480d90ab2155c3dd906b173613ec92c947708b12e6e0c78cdd134e4ebc92f47b78d6e18140b084f701060e2c2fe80b308a211241d880d9007a154c2ab86a31af20fac1c4806f0796126c9a387b710a211745cd84fb0aa617d42aa86a317b6048c823803917463bcc5d24b9b8aa6155452a8b9b173a077c779c59919e935e61d880d908b2212488393889abf186436290c09a8b03642aa8581082a116493288489a5f30048798c2a993f154c2ab83c92ae1325e64f8d2f095212ac64b4d2f9b1212c464e4d1f82aa47da65cc04b021e00da3ddcce719d602cc2fe86050096013c65c8c8108921eec6724d1da472027268cc41b246d340e2568d2a99731aac35b8c918096013c2654c87820e4332044c049190d00de2ac8557006e0222626c23b0556437a5f1c08101ba02725e9c6b124b12efe07e94ba967f01fc04e4ac987e2028a554c4a30271088616e87730441255e0c2810700964502448c6070bea55da01cc0392ad91d5e01c8bda8e27166c988467f8cca42f4aad422186720d2a0dfcadf177e06fc11082d70eae154c2aa867f0b9e2f4a33fc6ab0d461c52110c891067206fc11087570aa6155433f8aa9020a2b243bd956920da427233fc1bf1a4e088435b85530aaa1a8c33f82d30e26174c1e584968e271c4c3be467f85ae2a620dfc8910bfa1adc30386b90ab2155c5df913512ae19fc6268c91069a2cfc15e81bf017e0714016812302312cfe1a687570aaa418459f8be3035e484a648c31512ae4ec2389c7572ad119fe69387570b2e55a42cb867f0bfa17d43be868108ee457a33fc7570d5617f42fa86a30e2619fc5e94c87807215642ab808f021200b2626c5fd0c0e0aec59f8d78977f088454c4b3f8aaa156411f821c9123088459f8d5f11221d5c6a28c8712ae55ba448cd1919221d5c2aa8559069a06ec0d781c5197234bc66e8c4d0106224406a8d1d016a1ec43f38bbf03fe340a68cc7571a8a181c2fa85550ab20bbc68e8ef30439321e025804d2b192cfe6939585169527be6438ca10aee325a110c5550ab20a4c11089ef0696347c1068b3e93df1ae48b985550ab20a4c110875713de346468f8351064606a468e835719a127be14985552b0208344f793aeab1b32441778d1c9927324c1778d4697a72f4c6d547578d6e1a8c3ab849aab17146c8bf51d588fe1b9c8ea4757ab0e155c0ad8309048e154cac18389260a181c2fa8756ab0f01e403d8308a9bb1b14a854bdfab0e33925e9cbd30aa615545a094dd17bd365e6cb83c1077e36526cbcd971b3d56261da83b31b3d561e668857719e90b0e0e182c29a5334a46d553998c321b149cc91b0ab0b255c19b93b09a5334a42bb8d90ab071adc3518496ab0325d44f8820d124155be30386b92add55fe0ae8548aafb0cdc57953b18bfa181435c85f515e6256c9d8557b985e32849f58cc6aaf308fc10d52138d6e181c35c85f50ab2155c1458197014e063c9095577814e0a3aabac23b21bd55ce0c9849a989b30f46248357189955c62028388a2bf17f435b85530aae1a8c8af918ca06f1adc351903702b6126a88ad115223955be9d78330aadb06440c29140aad711042c04d3f8ab2155c69f4ba78c6a18e45d34f2b80ea01cc2e94bd38aaa2f4a69fd06b1e552f8e69f8cf497b70634091819722812f4e5e985a10b322f8a5e9c5530aaa2f4c5ed4d2f9a5e337466c835519a9411667a904519a955a635586a30e2d559e35b86a30935559600693caaac7166c6d5556196922cdc2cd8b3eaabf17ec301867e8ecb14643b25225a44a2312aabc3370e7546d6374877125753fee23f91b49fdb1874360859d25964522720cffb1c82106c7f64e399c7210847f1517d8d8245f2722d0011fe6106c722444f87c2113a807c64d009e01241eb900eaa8f0f4495955038c86540aa94c6510dde5182216c64d0bf210b433e4e47a2c21b0430a86370daa391c951952911a9458630a9547224943962db9466935f26c44d7802ca14311842054885a2c202da267c6dd041a15f446a88d31026156c26790e490231dc43b047418c021d023e9c1450fa51e461ac8fac8c8f0f14841847b0856183a109c2ef0425161e32382e10dce0834367887f110a40ac3c88811223242842c35541862a0d22871d0e30d9d53ae0ab933e8c831904aab54bf8c8a402a37bc4fb2291113e32b844e8643141c23f94eb0dee0c8446885e90e9152a635791f48d9f1b8c367547187c2149c3a046e58dca52fa45dc54b2951219e3928737118e22fca3895408d33152c30c886722391a5e34b868b0d221a6445d555d8aca21b4462911caa8b15542a985d4a8bb187427d945ca7ef551445f52318d8a) (ReplayFast.packedGroup 6 0x56246c483c11b1d17f60a7814119390d4e10e930118ae31546208bf9186e31441e0814f0462036c0dfc4ad1c7d0286ac18221037e028401e86050aa6155c8d483892ace01bc0918bdb11224332050d5830092201cac380a0824314843ad943724690286ac18221037e00dc0eb812101421522110c07b00da201a0dfc5530ab200ea090c037018606fc6cb95830242315c6248c41046e00cc9c08047007e31441e18806824300dc09081bf829e05346a84121aace00dc0618d970c0e17d40df8121031a508a10ec033005e30320dfc041006e560c2aa910903b20a4c3eb87dd220e487420a8581037e3b040198d0d2712342a0dfc22321be33ea090c041198e32d4656823700664e02061c0e318a50286ab380892b060124403807b0f7a00f469f80370aaa15642ab8123005a255c10e8087018655ec2fe85f50d021aac35187170141030e35c81d70186325c1108121037e0abc0e5875b22e60d4a110cd9f1a66363a0dfc6ab0d461c5c6a383010aaa2cec90d89ef095a35ca090c6ab0d461c5c56d876902421be46a684ad191904866ca94431939030e043819f0d561ae435b84cb00f601d435187171b2e181c1108333024215045688503016606fc45780c3017e02843b98534915f41b455b8aa70ee604120dfc2c5052641b43b981bf0dc2324c4574221855e08824abc0492b06048c40380790f7a255c0e3917e92af1aac35b84c5026d201e01e86b70aa617d42ab86a30712126ca68812321991ef6024803d0d561adc2a985f50aaa155c35185810786233c22083890992126ca688c86806f00dcab3819303224c8a3ddc087011e06823b4ccc1198e1be465a41219b3e331c01c8ca08143155468a87bb0e26168459c4039820643ca01bd583007200dc61e95670aa6155c05083cb0712012401e86050bea1564675876919ce103c1de80e7010e00b407e8107024232047e992fd028a088c125823f0492333466c8cd119aa00cc17780e525011da62ab8553014233ac1e5838907d6155464f867701721da45ce8c090ba6339466c8cd50446011c1d981510f7902860248807079203b44ab95672772028467a4957993e255a403ccf5100e33341188033009200f430385f519ce0efcab38ceb14ae335482280e5171a4f3c6408107219a021c1454b8d81ca012401e884d19de048c22f90cd07e2021c6044a57aace33ac6738cf5009200f435585550ab2155c3518c4d19a2295c06f8c09010e00b40838c81171a336438b86f905de2d942a0956b17bd2e36ab380490aae156401e8ce714ae037c6048087005a041c6408ceb100e33346268cd103d203ac67a83bf048e41f41e18ce5095a0e5c2a081cb19bd295e4038ccd189a3344075956719d6022467a8ce7077e08c40198049007a15642ab8a571812021c01680fd020e32040a2928105de2e0c66c4a5799a201146758cf519ce0efc66682310066295c760885b17060de466c4b83848e463a52bccd103d233ac67a815119b2091c83e83c319ca2f7c1c18ca90102026c30286b70aaa33bc27b83f11706027c0cf84df206e1dc43d283350ef606fc3f98b8d20724a224abc8070c0e17d41454807aace4c1466c8cf5100e1aac351808919d61c5c37c895704ea09cc0cf49578bfa17d482286811681201e98280a1814233623dec0dd117902862a9855707920e241f58c9f18121adc3518ceb09360224654808101421e948868378807300dc01c8cf689af092c83e40b9886a160201cd5831972560c26b853f18b206d489c80390172145c2209313227217d42fe867d1ab636446d08dab176e12b49068ca28f77155498d8d148173181435b85530bea155c35180b889af44e4ac184d70d6e154c2fa85550aae1a8c1e48c9f0712126ca1685390b024e9462c87bb192e2e445c99563172d1eee0d6940889af105401c40b98712126c0c8840e807331640ef92352ace064c9914037ab0600dc05c958301661eec35b86a30936560c64f80b3007a255cac18555082a160435b86ab0996154c2ab83c9071202cc29c8c970a7a337401c804d1a52270205cc555082a1604672841b19ce154c2ab83c907120fac64f8c09271a1e9435b86a30936443464f8c0901a600bc1e4803d0aa6156467583b30172320425693cf028a088c26b803b0dea3334aa2823119e902e609181250166012c9929140806f560c2a985550aae00dc05c8ce50b020f0c1c484610aa6155c1e1838907d6013c35b86a319ce33ac1de87bd09364bac6a28ca88f7b18142fa840e8173560c2a9855701720f2464f838907d61ef491b8c268f7b154c2ab83c90712155423085808173560c05987ba806f02ccac1803718c632e405c87ba817706bc8bc40b98172154c2ab83c917460e2205ccc9f185e02ec60a80b90f7a06145fe47bd8d6e1a8ca6f47b5827e201a05cc0d70792327c01e8c050172300490e87b10f9235e205ccc05010608d406b83b501ee0104059804b216205548a080fd020e2ff43cd8149183241c41218c11181a0a5c0f480b925121fd43da40bb993e30bc1e480b3007a3bcc60280830176016c05b87b10f9235e4600804b2282223c0838c1902922ff205dcc9f076a0f242a98557071217d42aa80bb052655d4608857718421ef40d7942d14ad1ef6602838b1802040c29c8c971a5d02ee64f80b3007a301404180bb0f621ef43e48d791802)) (q (ReplayFast.packedGroup 6 0xc000949902ca09543ea483f8ee22e8c8f191570b2e506433184531221110e30e8d73107e21b42b2883b10c213ec4a0877b125a3d9488985030a0e110a496c77b126e1704610892c888726b44dc89e5088627d24d6cba30dd244044d64d9781e611ea6cac3c908f5239e47389309b23090c18448e78906513447348b788f2465a39cc3371e7a234481588c10e721a3c45b473da18a1cf24a6c33f1299363e0178033006a3c3c13a8dda88d718943bd846b252622026c4c3d10c2e114c1fb46b38d66228a3a0c5130e8246d26c3d4e7278935e61c58c50888717042214d73805e00d41e984fb07f534a697882491a51159601980350d8a15926adc33715c1348606e82271a422f8a0eed0b303b93546859950e903b42cc40e4d4da166476a6a3d0b328b511ce85984728e8b42cc3a24cc9a16633226a2d0b3216134fe859939a812f42cc04b4267a166099a699d0b3245534be8599142891742cc2454d29a1664442447d0b3111d349685990ee87b342cc1ec43e7a1660f9a68ad0b320e1344685990649a1b42cc82e402da16600b20dfc145037d342e10686b68d6b42cc35a82e905ce096c8ed46b78d9e1ace868907a8a8f1adc35686b30d4a52f20f0c1e10a8d340e20f955a99f7107422c901f26c133de30e95188187011c06140a181b6028267ac0db27e51a6638f869886431b7c1904cef8c2650fa273c6df09cd0b4636d82d0981b011c6064c2b88a630aa675c619246104863a9812099cf1804aac4ce5844a490266fc6c12599331e3618cc698a703b4629422181d608823b2c0d5264d149e3788764889f149c2274aaf8c6e2aba66ec0d3293d069e0d392de872f0ed41cb4cd98e46518a66aceed1e853346361929c999b1b549514cc78daa4fea660c6c3280132f63bd871899731a9495c4bdb8c2e4eb2007cca52691002e1f7800b0f4a027c004800f17b5030e07180c2996b04fc07f84b1106e4c5a656d3f7229102ae8598387090e0f9c1ec80ab082132a6a5a91210d99328e2408c3c9943013c02586ed2171327e34f86a50995327637684ca9933053c0a686fe992f3a4420d8e969927102c646c5490322126203ed0b3015e01f426b81e32a21321e3858705251d32060a781d88983055c099813909824a3a3bad0b30ee930361da8c0c98c703540b54c5981aa442241bc7b3106e02dc007839098af0d9c1d7837a8f2f00bc06f879698ab00bc069878498a710d40644c5189021bb42624c4d80ea01cc2eb4c498db218e41c7859d108b15e442284229883142c52f4c3d8d96126a61bc0db26d130be31c8871108e114c8d24c2b87a218e42114c2788f60f2424c4c218dda448a60eceef06b63dfa60cc0ed24b93056318825d01560a2a608c1bb22f53036019920698130554087936c980b0514095481b903613e43c788cb09d6178439d4c01850e0a340f8803a97fb42cc23991a897f3187c2e093cc97bf42cc0258da497b700d41f783b723112ede2f98603051d2e8e374877121912e7623f84ea8c83093c32045958d8e1ddc2ca4b978c26191486990bb211d2e4e19b8aa697232304aad4b8d82a238fa59dc64921c92a9e12794be94af21c491149ef8dc20cdca4d4957a02e432a467c451244522be31b86648b6f1bac2db88a68f6b010c3da48a78d961dec38848918c6e1854343480787a613ec81347bd86020d723dbc6150e751da630e91668eaf1a7c356849e8e031b248df46ab8c620a2a351c14d1ca9181e06293c127cd181603f80d31a3a527a2fec8f50a1623ca2abc0ed0aad17d611f83c70b0a174a2acc3c30e01155e1e2843508f5155607683c5086a4cd41d2445b805e01049864353895600e2157c4ab025508860e282af018d028686786b101410876901936882d7040484240c387623b02060c0eb278d0286ab2809e8113092c7e9403d877a116484d84d2806f00dcac1803d0d6e154c2aa85570d4602241e58389093604941f592fd0142327c0c580af0442201caa285d320ca012c024803f009a1bd432f85fd018603046ca8d111b12315469283b10066106c22d40c1914e32f46c38d03193102860449583079617d42a985570712181420786b70d46126c0918125007a0304ac180890796154c2ab83890bea181420780a1006e2e743de83eb0bfa05ac05140a1806e0224ac183cb0bea154c2ab83890c0a103c5ce87bd0d6e4bf410e86a3093604942aa8c2b182a30340a7822d01424bfc60088cf0086309c1d981be8143560c1e58b9d182a00dc02580a10eae0d6460e40a1806e560c1e58b9d182a03b47e9824b06b63062044d583007a1adc35180a1193e126c0928123011203062ab8559009600b49928133026e450406081c727490226ac180a107921adc351849b0aa6155c1c48c9f007a181c2ac808901660d4c7738bdb24590d4e01b80d50aaa560c1e492ff119e1aac2fe9301193e08741a98c2f185630046138c0d095a08c471f4353ab06327c10e803701aa154c2ab83c907120fac2aa8559271a1e943cc82230f6d0226ac180a10d6e1a8c24d8123024a327c044818d2645022601b9583193e0f2435b86a30936155497f88cf0d56022401e85530ed20d4c77391408ed300dc06d802f0aaa560c1e492ff119e4c0401e804901da01f4111876881132fe46158c01184e0224256803918091ef607080db18291da62fe93808d57) (ReplayFast.packedGroup 6 0x1b6c36b8b5a9b7736fc6dd83551b79434e15482dc9e1f010c78750979c6639b43cc4cd599aa3de26e8c35b1ba13d7e13d909681d709240754dcf86b6373a774cf5f1dd141e62fc91d0974f17cca59436f868a0752140c26f05010826394943b04120dbc83c40178c6e2e9a00ac017002a060a868c6d1250943362fc945e9f4f197c95e85a1165d3dd601683e706e93d7e7d38f749e7f3ba479f835b1ee938467088f5e97c3066c13c819c97b32f645f08bd0a167008c8594fa786ae3e9a787c0471e1d3d1e7a390c586b63df285ec3a72a4536d60188033005e36d285bc025285142ce01381829bdf010c6f74e6d808639b27c0c4211f0142c693f865922dd3d3607180d51c353d2e7a58f4d075e3d427a5c3bb076a3d2a838c09500590dbe1b783a2a0d715641b490769cdb011c0228e6c9bdf01140208deea0cb013411d9208a0c301049c0505da67e3aba2d1c3cb0ab2104a005c3ef26e2002c3d285a323151a8e65286a29c0b0edc93e4dc99b8e0d5c6e440eb809203aa6e1d3b30cb2509a6d8cecd1e760d5c79b466b8cd637f40698dba9b5b36c46e180df01b236b26e1cdc301a638126d8c0db01c603546d844fd89be13f2822c14110cd41061a381d49b5f012407392088cd7036c06a8dae8cd3078c0f292088bb719ac2ed86688cff1854360867ea07318dc91189f5253d40de1e583690ab216cc1d2501f80d60c42207c5f70c12103a6c2d11d0d8a36127ecc2c51fb1405e32a94609fb344fc1ac83551dbd3bce0a38ef29faf098c8a282bc9e87175ca9492089e2f10149a54f1387623fa2788c04f07864822787c0411be13bd606b80dd1b5906fe02181be9de7052c09f8e689c9705040a78e4a9ddb03fc255871c9dcf18ac771c6c920813b6e04181669d970fb49454367876e0d9c93e4e97820e532a09bc10702a6128c09b4e5d9db63b2c1aa8ee29cab0a5c3024e339c66395411a82271e2d39567198f1104563cd2719c229046e08cc7894dfb8476086237fc6f309950c1618282f5028a1bfa6f4c08100fe37ea65ac3b1083232d26edc1490f351dae7198e551bd20fb46ed46c78ed61b1c37487150e22092c0ae83089cab0fbc1f88fd89c673f5c6f283f31ff9383e709841b1ea5378e722841d083238ca6d5cdb30836378a6d2c3b70015244612789109b430dfc0164d9f8a3a4d726cdc3d9216d363e2a1853f1ae7057407b87748aa7095c2a9862b0c1d1a661ea86390d31347635386bb092d32960a5814f02a2393262dc0e9036a4ccc220941097f315ac6c69192955b03e433c83cd08f50ab60f782ad009a0f2c2b5826907b24d4a09ac10f026912761d1919b090a127252bd2b30cc21aca25ace0f06be05040a784b493eb1b8436e86df16b5279656682e115c103ae075920893bb4adc01b90ec88930f5c32984489397013411f92089373199c85d8f44935b165c52b49a18c7618e431a8aac932311a4232920893171bb43ff4987818a316a4b1c1b90331257e82f81fa92ab1b8417949418d8254aa295c52b24e924f69588864925b4e7c9f8407180e20c2237dc6d9204a21bc8f68579094a1bea488c63b11252436370833705c250149ed88bf2aad23be1dc837a91cf51844f548e384b24e72470c08102c9237e1238243050d2376a7a838891b7037c9b448b786624a3435c82e91a99228631593cc90f300c40a380e10f0921d60d89408855f040c157486781a6329466e469b83a2489c0e7431d8d360c7241fc3d30dee13ec96947f78136066a34bc31b0d1e556a2c1c33710cd08e611c8d9a8adb4d8403f8d1c87c70974053816f07c5105e2c1906085371a5c127871f0c2a18ec165873b118e22fc465909510e217c4827882527460a6ca43941928a20d841ae80d9082e08ac8e94565816250d48d444438b8219f2001c94d128a000c47340af8dda541203ec4fb23f1001630e8d72800724f4002807d000600cc05785970886172c2e6856d0dba1fdca6d88d50aca21eca0189908fef1dec001856511be261c23388b70a92078c904456d800615944d086e92a7a23ba2b2c77b116e54fc0f181df11b64822221c005128102be49e800500fa02bc4ee86190aca21d480a91e3211e27d2057c93d000a01f43bd80af08e24b5c1c8c601235102be00189910c32159443a901523c630844d0898b0c7a445a03ec00300fa265c46f877b0ada2fe42e09131116e1c641c29271048641f203ec6c9070e414431492ad25c612642e388e3024a48240578d50800b24f400186150d96001443a8565126e237449383870c5240bc003c2050156125a002c93d0cbe00d40178031000e00143b891e3041e45dc1e58e5d1bb6363c0cb8f4f03223bd47d7400592aa40549f880050b3225aa003d0150006001c8f1905113424fc44af400790f2000c2cb85c90b8e00140038771041e0e4488f844300fa262c8a6890c8887083c5d188a3130e0e1c8c784988723083c5d187710b8e17242cb83911146258a1c8c95f00fb00bc01a838722b6376c470807c800b405431a93f10009083e36587710dd21c52003c9a122b643f44e588a31371001643c9015000e001402c80570dba536c88b9499114221641c887f7041d000e38f861d07a635cc41d84430c6a4e8430e8d731076405427d8841118e555ca60868907a6218434684eb09ca000c2818843114a20fc4aa4003800a))) (q (q (ReplayFast.packedGroup 6 0x22e7d4808b080139d61df83bd1e2539a687a8e751cd23b5a7a4c28729860a3224ad1291e9110364ac84710c9210342fd9080881b1a14312840d092a0a2a7cbc3bd077e3e5a84dc4cb0ab2125a846c1f528f939262c2957888031004a104d2f9de64722264c4c91de61aec697445d89a6426c22e4b658daa1b845b24dc79ba2371a6e9c15b25490c963968324914322847244b9f973e374c06f8f8e9f5309c4142860e8917131c027848a9de71a7c35284c896cb1b745b248458086211271ac131061138b671a8419083a38b2724cef3240e05147244e4f9f5216146264ca5a3ce423415c46a38d46329472750f5829e43d2727ce4f1dad257e4af828a9c9f05240a68e4ea1bf349ca0b504b8b663b8a406c6e1101a0a82693c5bd21bd07e608581f88c5f349c3174abf8b3a168455f4e3f877a38fa317c25b0c5e2e9c83c860e9f73120c24d4e839f7212b4741502f95a20c0458e4f9da61e2d02773d177161d01c60398070980318c4600412f8b2e40ba08cc12f0231110e30f84428b7f16fc38b4e7f895212c473f4cfb8c2645122e3c5c7070a3b9a5d7c47f20952e7e7c78f9d1ba633ec70f4b95973e14242838b94973f2e7c2858bae99f70fc467d426384c63a92441c59d0602503c3478882a46f00ac1d34bb395a60c0459446078dbe181a5acc6cb0e2d2ac65d98ab10afa2d62918c8cd075540be8288b5e800f1b2c8178387000d1ade321838f0d6e0a5c214522b8caa519a303c6e10c0d474e3608b489aaf355c83d51638a12458a8afc54d22bd46168c29458a2c70f54434509984760924a1d4f6d84be474a5ead201012d2d7e5ec8bd4842b08542df94168c0f1b545af45798c6a167417b857904160e2c30345df8d82177a434c8692a9a3db2456c45107e9206e9ef881b115a426418e40aba05e458c10280aaa4272b741288b46a33b1b54a4c50e390320c6a7d9c20d21c5177e17085df29e13ec645f9015215a231c43888130dba15e420c92229cfb3ecc7d884ab1cf93a3e2d99213233930be32a82170b2502ae31880aa8bbf177c2f184a710160b42432cc2f10c91bee25584a91d1d0c7618e944885db516417686fa9f2b3e5433147158d5e1c528e1c4852385489e7dd8e8509563f02617c617185d486e22995468c7f0e3c31f480585c220144aa467f8b3a19fa909d19b1dcd1b2637586c925691b9618086e48dcf1b9c17088aaa423193c865c2d728153db66ab90ca91931e3c46487b69cbb373c72e4f398bf2180433e442d885a53e26e7cdcf1eda0d6c79c520791423bcc72741f183e215a26edc23301ae376a7d4c3c72676272a775c559040e3c42759ca23066e2842756cfa91dd5171646f83128b8717142e192089b6702040418db284c73ab41ad8eb28133098c04c520389320f248e64f778796272a7a0cf771dd60d6c7a051f798a600949c24dcf86b20d5c79943bb87760ebc7f4470d8e1a1c1c35e47918f223d226e4cdc906b2373a7d4cfa906ae3dda8f8c3e7238600b285fd0bf15cd47b6201951aa3b71864362955ca1eb05140a88e669ceb05340a08e74a00b401475084ad1fdd3be623f83d525b13b167628ef89b431ab424b47098c6241e487a841104ba09646d041f983f21af22a9c65b0aa51c0e38487030d7947662418c3c894301d425051d5876a3f6a751cea3082539a60a18e68a3a7085c15e51d1815a03ea8dfc6c30df9469636091d88dfb1b5494c86fca3474adc97a8680a09718dc82584eca32f1b2c8d151938d4a1ab4388518ba5261c428c4c259005942de36591c2a0e348048b848158c4a2052341c5f90c021a0a804cff3201215dc7964ff7a16642dc08790709eeb3fdc7ba517786022b3a206c623081945be024804f088d459e692844a85b30b6416d9208a2bf1c8436e918321593e6e1ad8f9a881b103434150bf85c22b4a66ed38d24723372158c615217e1eda152c2a50562183a731c61527561eda007c083001d37b66f682971cc5455e4198394a2931f5c3ec87c5219e491409550d382064c0a35cd0cf26e11ad635c86b49b4b037c6d2400f81c6003a681c6371a0533e60a38cf89593037c56447678a421d9a11dc23b21a51a8e0a386a2a03f01b480f40a381ba028a6c2c6191b090abe0a782ae98ab010462a4c418a123102112c22524751a5619b86949c9706e4a8b48a1828e392a2e4c5c911413fb630b941a979b03540ec4845828a2f3231fc63f108933e606d8cf89a7f18d47f646098e5a34fa2fbc5f70c121042751c24503f5307660e8f489d2318c486684109cdf3a4475185771cdd087606f821ca28b50f42b0449f809e00b41f38369093d3df61ab8f7ca2873d1485d88ae840f081c86851419d2e073a175c2d505a648220fcd35705d607e414448a1840e22827eed2970ccd391607691809c6b38d47ee4e39880a36526f1cde31c7239127d2c3551f4932d606c8cb4a27f03640728e129eeb3dd410190eea273037406f8f548ecf0d14a9387670d5e47c277ac6152756556a335cef50cd538d62108e34a043408490851358672068a890c8fb041a23aa88fc6350c76282277ac0e11de94446318828ca21302c40cd50ef8c62096414550ed8be65382872c3571f3d36c67ec8db0a1bf16fc90450dd8a961b148d8872323a902661ee8098856b272c15a80fa814302849be4f7587b236847ba4dbf8db2) (ReplayFast.packedGroup 6 0x1f149c3857f089a3944757812d1e2a025408482ef03063cdc3048dd29f0314e4766900d1b9a48d47c08e12a01b14e48068ecc9fd33fa46e6818b1d5e3e347a983b31fd712b401c4fe9829e036c7ca81d91d5e1f5c9e491071c264d8420a919b1ea60ecc25690f69f2b3d740a780db03b21f647c28f4f0d621f5c3e292691ca2372473881031a564cf42518f531f1b10c48cd4f8587724d627c0c0d521ed3ce601593789cc3038c06d80d51eaa373497d8e129c3b0ee41d98f4f1ea60da4924482f9d821efc8f347b5966a2c8c27d8afa8b4b01ac03b80790cd10df609f80ff0f6a047411187bf0f863444788882f10be3d8c7a7837d0b4a36a270dcf13142a386670c8e1d1f1a106c7c24e199cc2386420c8e1a9cc310747c04df5a4ba3e0a64bcc971be91d4e8bf81a28b13398412d83390b1207cc19c825b0b121c9c12080b10ea6078c33484731e370e0c20547538672096c2c48727048202c4396941f024a11cc205838309260bac2a085490ea651d275fc2e902ea45ca730c25b067202c440e922c9cbf062487c4deb8c7616747ca94b89b6f1db482c4d1988f24be2490c6e92a79132e374950488c7119c90740af815e19f43bd84630d961204490855909963142490c6cb2329132e28d84ca8d07244c48f892112324364487467d81621dec238953f203a1a0c33e820f02ba45c233ec77b08e214fca3d8623285654fc33e8ca103be14d233ec77b08e214fca3d926d0c4650aca9f86cb1a32172c2e681dd0cfa1bb429a4d199a321dec2388f39203a229c0c892709a331deca9f48e181c651a23eace5f1b6e398468c8dea8ec719643b147b387e24e2a3b2c7d709a6017c0ec416582ca3a4c0e48fc682cb3fac0b28de102823f1c0e58e310eca0a4c433476582823f1c0e18ebf020605946f081cb1c621f5447087d106af1f645e641659e363bec1ab8fc70386072c75f81651c610d5e7e381c303963afc71880d50eca441c3eb8c811fd105961ab8f8705261f5478d8efb06b23d440b28ff501e2091c7f0867b05b9059604181030f6605923eac3151f8e3fd43ad834a8f6703643ea87d10f661f6490e841d1fe23c6c9f98efa86af0d5c7f5cefb1e3706dc7e34e958a32150a6fcce0905de37e2694c5130a8519f683f85391a5219f2049c5df0125326664c830706bd12be025912e894b12bc2528e9c894f3fac2538e949c1b481c09d4e0ba0420c6a66cc35110a52b1e2cb8e46958b413c80a83370a12487a2c1c337049e160c345868f19b2438a40bc6c52ab51a5e30b9446860b3a5c0cd42c99c160d5c70642c7a056230434b4093866e093c431904f1042205c437855b05c21ef436094f120b60c1416482c7129d02460488093019d2b0e37686cb09021af255fc6df222e141c23f8f1a912718e44494713957e1c4c56285a1158d2afe5618abf15811f861d887e09b4f369c0bb951d231309748c4527588ea1282932c40307fa183a41bc0d9083620da923c145248d497625684ab1f0944de2838a16970f187430c8b8694bb297492e8a5d1882141c52950738c4a41ca806c0db21ed074e0b881d29d07484491191372019100620094749ca7394c1684e7f866e2bb24aac2fd04562552049c0930c1d1b9619b86e4811f023c82b4e7d9cfa39fc74152618902521292fc6e30c7d49766208a54a48b165c81c4a5b876643da277c50914b500de01b84ee8cdf00dc337408b806e022a920c03729050c9601b832483f300dc0fc4fa9806e3ea2386c0370e1947b601b91ec8e0700dc3814815806e20527fbc0371fed0a9601b82a49ebf00dc7af506b806e41aa91dc03725210a0601b82809b8700dc6e14d9b806e366a7ebc0371fad0ab601b82ac97f300dc5fc44c1806e1302643c037190d09a601b82688c8f00dc3235239806e509a6a6c0371a99124601b8490812b00dc04a4743806e1d0a912c0372889488e01b9260892700dc249442f806e10ba153c037054d045601b8114a0d300dc83442b3806e0aca21dc0370875481e01b928ea0ef00dc83b51e5806e479245ac0371169226601b8898821700dc0855073806e41ca83ac03720e9183e01b860e8d7b00dc35e51fb8c2a488a158c6370561459e32b9166a24f21cc8fd4c2182ae3452265c0370a2e1bb48938c21098240dc2655185a11e2a8a168c2d1007247728bec62504b622da71fca670a0e29c269fc6c515f5337e36094c1118a21bc46388710c2a45f466f8d3f283a5164022822708ae38fa85bd185216d0bb636094c1118a21bc38f86350b3a0bb466f441f8c6e107c3db50b78dae42da71fc1511c7d42de31a94b6a13f00dc13d82a4a1331b5491247158d4e1c52849c9f51e7940a60399098975f141c5d740078c62001a216c42d088d206e19b881a97ab19e45ea456d81a615b27b6c485216d225e19b90288d6b18ec84f44018c4a1ad2046c08d0801139632a8f6c87770ee41dd42158caa08521dbc4fb1f7a225c34483d30d26424c272400b876e002a15ac2a905690c1636d83049a4300bc69048b78e5a22da14dc3370535479e0a3811e837f0ecc0df4d518c5235428abd1570f0945de1f6845ea28b142c28389a6a25307249684dc9ab163a5a6c3c65b1b0d36ee6e48dba8f970724a0446738f963012337c66f0ce543d61f3849a89df1cac2775081974e0a1c83c880100753c4e50783011441)) (q (ReplayFast.packedGroup 6 0x114459a854b198222e445988711152521c55e847f1571236e3618b34836714cc1ce8ba30a5a06cc8d78481290a0e2c2ac84970d7e2d1c79890b716791d4605890a0873b18ac29685330de21ca424087ff0da243f46489485035e481c1ce85412312236a0d9c5330cae2f9c0d9875089eb22545788895174613d4575817f0a661bbca4086c1150a077c819922915ce150457084510af313ec67b44f5912a2e8c27a947f159615e40bf44f595962e8c299817f09ea1ab4a40857991062a1227acae5289a077c1768ae70ea213ec57042bf8af2409444f80c509ea507412682be89eb153431a859d0af221fc812830d113e0f3c85444f38a2613d427986010d5a4aea381d2570e05272e31c83d108a6109a4a5d2331d652526abe8b4a928b189416b94d903de0a222c3cd5b160515ce85a89528adf0f848a7872b27c646f46d391ec85372bc454b8add163e2c442c38b3c852b49cc388417f853614c45a3817f052914c629889cb165114c614d85311692416451045318a622bbc56d82e10ade2a544a58ceb066e243459984fb14422c040ef834122b62c3c58e8d5702c2442405881251aa115be2988aef1726187430a861916022d049b38b328a630ce4875817f053614c45a3894b1442077c0ce819f024a0c2c6d880f104ea251435f86c5166615bc2b982491fa525160bf829b0a622d1c4a28b49129643ac56d8261152a191415088d111821d1459486f7280e2c024a2c29b14421d9e0b8876689c70e3c7e4429b928a1d1c14d8aef13962ca44a58589160228849fa84e3168e1df486c8401161d25165a48a210536225457748db88d2191a3a8c51d21cd138e14d875115dd0c7e271831e85370a6c19f8b4685370cdc14d47a793962ca427d87a716010a6e4e58b2905362d243e98b0109f6243456d429b9442077c4e58b29128a252429087731682150422887d3160213ec8fc829b118e2a54420954f11b60fd24e5d2331441236e1bb83ae8fa71e9c59492dd14411e9e19f8b47129616245779229161e02c43e98b490efa2b1423888bf08161e9c1c38b328fa748a4587894b0b122bbc0bf87290ee62d0430a8583152a196412b860f1442077caa78521075e0ff42a047a792961624aa18aee8f230f6ca3691508ecb131c779848129d24652196c32d06991c768bf91c88c5b08cc11b8664819302447eb80c88c13120484d40a9a38248343789206813302a404c45a587a62eba25ec6cb093612648c98089274d0ebe34f8da086fb0df4710806b00da0c221bec04d009637e4491436585ba002a1a9c7cd0f8a217c3b24137826e43da0ffc0ff279506960ad8d90826b0f1c7248585246d034e0238035075e4e0204ac14f07824e02008c14f0c59002e0088f59029e3b340ef80111eb2052c0058e5080233d640088e51012a077c005c00b22fe39c204ac00b1ce2150c0088dc91ca100f61e689ca8023002c738809502ae00f476685430a92398470e908521ee0404008403d812a002c738804b007a3d846c78f630782034c25193371d5e043c0d2917881a73d740058e711a3e3abc934810109be1ee43e792d1035a034a01ec00b1ce202540ab853903623d541de803d1d5e2aa499b403d8a723d540058e710362025409a803d0a2e43fc89f411f8902480a01ec00b1ce2347c25181a502aa043c7ae85392722145c7aa90ff1c1e00f41f884bc812b047c0058e710d621f6404a8ecd0a8639840ec40959e6e02546e687c310be0de47b187bf0fd2002c738815501de0d4c1e681fe86a7002c73881550f86217c7aa853f077a06c455484d281a73b6c70940958f86217c1bc86b10fb21efc3f4800b1ce202541a9805f01b6034c2698ecd1c26128c29c81ad23ee3d842548f5286a73d8c0058e7103b23b341e6815501ee07fe6a289cb048a3c540ff8f08812b1f0c42f87bf0f4e3d740058e711eaa152429f83bd07e2055426988db0023128c82e400f828e003a005c09500220d4c7ae8f590a7e0df4728800b06c912e688684d286cb3d541de84b880173d541de81451d5e128c2568f530322373489c808107e2027c3d087ab220e2144304845908be3d3c20a8e0500160d949708f6286fb0d4c7578f5d027e040c0088f55023a1ee43df91070f4e3d6429f83bd0e3a128c2568f530c123d3c1f688db1b9a03bc9c1913f0b4a0df2304d32b2336384c89f93b686a7061472880ff027e00440c38dcd1eaa3d7408e87bf0f4e2b2205cd24f271d004629c8f611eb23d740a284ab01723d3c1dc83531d5e43cc00893b507e612f60c38dcc817314e47b08f59095602e49238e50817312f41b48539024e182405c94e52709182629c8f611eb212ac0a28f5d1c26061475784df207d12f629c8f611eb23d4c1d98eed1ca2061429c8f611eb23d4c1d984ab097300e475740959d9a150c2a484b91eb23d3c04a8f8d1fd23d4c72884ad248d12e601a8ecd0282010c7ae8f59077212e470980d526be076487b93811ca21f643ed84ad04463e148868f531b9a36a402783c501e6062c83e8eaf1e6e0c0c99c44b98a863d647668d41279210e47578f950072373425184ad246a4c647a981cb26f60f1432a843d09723ea40ce44b9832e1e42096c3692709042626f80810fa5025628d85170a1e128c6a085391d9a053c7c0805f07820ecc70e81d91ec63d4c73887d706d212f425c92471a56) (ReplayFast.packedGroup 6 0x145c80789db0832273212ac1ed0a060bc419d87790ee61dec20989bb13f227ec288900f0532095220cd1471345104e3bd87790a06013c026841329ae19242d885970b261a7c3568419136626dc4b286c110fa136482d4419803e01bc807918c882726ac4f589ed0a22145c80786c1139e2704a84899486770bc40f6850306761dc43bb8413083226ac28f88fa8833013c026870d0dd6164c2c886530b2e26c44db8913091e42eca9b4413809e01344dd89f10ca6475a19dc2f103da140c027804d009201b4037893f2a5210644dd89f90a22145c224865313b627344d1858f0826451c4ba89fb067604144c2441983da013c02684190bb226cc4fb86530be2163a2ecc01b0032007400f85d9135e147c47e45d9809e01242ec84491255176628194b511aa21c42ec89b71312185c30d85a10c4e26a230dc04d009222bca0c82c520ce244a2ecc04f009a01b403786530b1e104c3138952883354a475342f1927e07b429d85032a520bc420c861b0b2e17643bc85b10dfe256c36086430d061bf237fc9fb12e6278c3218301237d17660f6853b0a060bc420c861b2a5201b403785d90ef91a0e18089228c3754a40358069009e0134024806d27ae16442c794d706220b7434f85f30efa411c19e834b1e7e3d047008f470df23dcc20d8e168833013c026841913ee1de42f885910d3e46ea2f8c06d00de176631385d8883354a44fc8503009e0134397877d29ae25c42d8887d13c22344362861911821e9c39a42f1aa52013c02687770ef61c3437585930b2217cc30186010b2e16cc4ad806900da0b7420a82f10832242448d8ceb121646a419c90110d05106682488d511a221ec43888c1091e25bc4ef8ceb280644744c081fd066a4ff2178c9f313c625cc48f86130dc20b2c8a142e5891e241a14cc9a3228e276a12ac04f009627c44e684810dfd07b60f69529127e0124027844703da24ac035806900da1dcc03787711e860954389854103be23f42ce88fe84ab01ac034806d03da1dcc03787711e86012402784471256095414c8421083a186c172804f09563f6a14cc06b00d201b40f6877300de1dc47a18049009e111c49582550532106417884ab1c550bc6024804f088e07b4495806b00d201b43b9806f0ee23d0c14c84191c620b9625789c50b3a271a14cc04f009a012430d8e070aee38a212ac04f009a01240258e6f04aa108420c8df284ab013c024804b1d1610746f841ed83da12bc2a081df11e907b619f8941130e1f541ea8723009e0134024804b0a0a11fc64b84f509f6265c321907b0dbe234486a92db0206150471d84ad1c5e362c79085f1010639f43988733066e22a418682f103da0b9414c8254932f1504035806900da01bc0ef8902930f1f544fd850907aa012402584af139241ec23f88d1120243540ef93ff09d9250619f8987128227624c3c4af0faa25044ed89bd0a1623e4024804b03be073c0b08171112e25fa4a0c483120a46b400f806f0a8206148e648198092012c0ef8fe68fab012402784470a821e4e0ef88f28e27013c0248ff11c86106c7ff470d8dd6405a30dc04f00923f842108e368be3013c7ef80491c5e05140ca81930faa377c07f80b88b4f075c1b043658cbe01a4036829305960d92299c70d254914b68bf84f9a4e2472424c84c50da2156227ace2d1c810e76180817e836706cc18ecdb701250afe1e0947283671dcc0ef9494812717c40598b43112a02cc57680b3036614ac56c82bf13a6274404942bf866e446427c88cb057e25045d18b40857f13ec91489971332024e5d18093168106ce0598aa5066e51c455d9229155613ec0d98ac10d8a186c46388bf10822184827831d05c20cdc27d91eb1166202c5d18b4129e2177c72941b381662a945d18b410bbe0e7455a40b3974617c432b853309ea06cc05985a7066e1854914852d0e261bc424087ff235e52140d785410ab211448ca86bf2ab6231c45f8871209e0afa389c6570a6602cc91483370c2a077c2a092e508a21194aad88c7117e21c482782bf2332156421a84991d2e073c0b091cf15050afe38986630bd218d415f452d8a664d04a45852d0b9e1c4c7d581df24e23a5c0c681d08be30d1c40c40b3859602ca2d3c5f1058a14cc36885a7068e03144c390b1218e52722d3cba3036613d4510853105a30b8419b86150d82177c2f18793101622cc82d85a705a128862f882cb150520662968a208be313d40d98337174617c4465882506c2075c1ae86570a6602cc29883010da22a0c299949128fe031482086ad1d2e126a2f8c615066e0c6e892853081670cdc30a87250c76093c54a87370d161a3c705831b0166206443885f1290e0f3c8614a95849e18ec39288c7117e4254438904f2746521c2f680b308a250ba431c3371b260d743478b9110450afe4318aa2836706cc15f8a971443077c2999491018a410474b9270857f2e8c5a382bf036613d49108a2115ba220c59e4a21a1fa40cc5d185330cae54a437782cb049e18ec149872503be2b742a082e106020c2c5958b0308a2203c1e98617290e082c44e858d061a2f5469642bf97460afa1ebc3d7235249943a8479da0520b7215fcb47206606cc54a84f50e4a14cc32b922111b628841a3948b057e44b45af8bbb16ce2f2c82d847f05c21e7254ad2291711288646d92210e4a077c56e82e10a82))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc417b82c1067645bc1728503076e24d219dc019007e0a6417882c105ee0c5c30a81ed11f2435c4794317a46623a217bc2c106ca01241be804f009a0c5ca25891f133e185c19d82c520ce361c4f689b7211e114c46a8fe310e20bdca23433b8c6e0cec4db84b311364054150897286770cec8b74317a89627ea178c019007e0b041f5836500920df466e82f1245224aa178c0b1009e01246d58de485cb14448b742c183da23f214cc01904ab416447441b78d8e15220b2c33d0b2900fe01f80191f96013c7e483b100920df406c804b1d12059432f8fcd095a051422e4165807e0064024837d009e04a67e5841b1f9100fe00c803f009e01242818de3088e1e4c2a2403f80320594094803f058226da01fc129003200fc18b82f0807f00640db803f02520954a9492110c4227b448f820d12e5095600c82c113f504a601f806b00d201b40378255120609540948165003223cc14c92112a810a6614c834311d90a660db864b08861dbc0278b3b2242246c362867d015e144c4878917227a246212ac129124204a40b2803f003226ec9088019036e013c59d9580836f01241be804f009a3c9420d8f26825300fc094806b00d201b40378903009e0064024803f02ca04a44dd8de3036e146c00c89f9139a09544ed91472a7e268a12ac04f009226ec28a8de28253059400c81290a5623cc02780490a26378a094cd530032059412a81291366269c36088f3068a2594a7e897882530064024804f1bc6148447f88eb00920df4035804f00da0c44094425580920df4035804f00da271c4d2831112ce04a6180812882cb00fc00c916f02ca095428e829913f1095600c803f02ca012402794f907c210b480785c104aa268c4ed89e719421b1489e89cc84ab14748b74165a2de0b0428e89fa807f006401f825522de0b0419d900f0092013ca7c83e10c9a0fb4024804f29f20f8480791ff0826263c46890d5079e19348b787470cbe147c17292db02c20592209cfbd12690fb64eb899d1f7a42b43a686d311cd0c5e00c82c084ab095449542f7883615dc79342f193ee0bc4027804905ee0df2178c30112e5095612a82f085ef407c09442f1807e05fa12ac03f003201241be806b009e01b4189868302533e4420d8f88807f0064027804d00922cec09484471bc63fcc7969001007e26ac2bb88d511a2402443d88c10b8226a416089b723621b1430c855f07da19f44c441298cfa013c59d8019003e01240378129085a53e42e083cf0c1a0f841c482c119420954646876a84ab267c4ca898f13262bdc36e863d215a1b1430c847f11a246848af901b21aa0cd416f831725b647f44bb41298e8e006405781290a6a07b60ef854882cb432c66c834e8253007c03791d9232e15240c2936507121804221403fa15a41244d54019803200fc4a987791285006601f81ed04aa059400c8503215a2354409812905ee16744a982f10d6624aa178c04f00960bc449742f7936627dc17b862713c10bde027804b2a6a271c178cc9f237504a612a81ed02ca006428f88ff03da145c28f8511082a01b412a857502ca0064037865f0bae00fc28190ad11aa21c4409863d299a0bdc2ce8129283a176c2f086170c260bc44e48627137d0bc61d882f101b2116442588090a02409c47c4129809e013402482c51b0e04a41788297067e247a178c049009637dc2568e3c82530b2c48b403f83da09540b280190e5e1d1ca9281ed04aa059428190ad007e04a417289a50a3623ca172c5030a22145c4e289bd201e3ef44c64129807e07b412a81650c7a04a4403892b0a22147c47c4129807e07b40948511237a2622094c4a303da05943a381290a6a23f480788f0825300fc02780492a7624aa01fc25503da140c0b290ad11a24354469874f11aa211c31e86dd007e43641ea82e50d6611fc1c792b325b612dc55f8429077e040c0a280d908be213442487c9220e04a4685932685cb05940f68255007e436400c82e50fa62672172c1ed02ca00fc86c81ed04aa059428190ad11aa21ec027804b125e24a464f9195070e0ddc49d859b0c32461a115c9bd0a3623e201fc9350037145447440198a0642b446885750036006400e801f0dea1ddc3bd800305ca27cc17889af007e275428a88fc807f1bd485688d30e9e235440988470c7a1b7401f83d519422714359847f071e1b3c9598abf096e10a411583bf028a036485142f1a1aa140c288851713aa2714889922913350b9628190ad11aa204c17282f108260cec4db4413914632844e442f185e2267c65089c90676486c4db433b8a3e2402178c5992556278a172c6150a0642b446a88710c7a0bc4332833b288e0b14026804905ca24a41c894d886770b14027804d009224ac6c382e485e3140c178892b0a2224d41db922912510bc628182f1194224ba178c5990b2e42b446a8847071e30ac49d9051125105960b2877112b505960f6816505e20cfc4fd42f18eda1484480416584aa07b40b282f10eb61474290851911fe01b42ba806f0bae23f4027859d11ea23cc1c78fc685e31cbc12a81ed0efa0596035806900da01bc3bc87730ef627ec4fc829905e227340b2832f8a2a240a178c06b00d201b4037851b120505964ed89bb13f21b04251950b0a6a268c197838f13f215d4027806d00de17544f395550b36186443f81651182449214cc5030a22) (ReplayFast.packedGroup 6 0x1b04298454796e225ec5b984fb19bd15165bc835516d504eea04813b0272151c24d8499005201e48e5451587d61454296d47f09021bc428c852d0ffd14565c08b770a2a2dbc2a28b7d0ee649bc52145458a222dec28283d308a6312457586ef2a9e290a28ac1b3148514462958a108a0313ec7cf44ed8e5e252a1cfc653073d0b261648dfc89d33e9c0bf4115a862067a085c10b022a06621fcc8711082185c1fc866701360b148f442a985520a2219dc17104b60cea163c337058d0d5630a86c1205a0e3c43f9025216e230444f955b06aa5072273c503066a413226cc635066e19fa26bcf9707663e2a264c3bd07823f8225ec6030bf603b445a44b7870200b2035c06b23c912be27991690a8606147dc4015802a15ba253c015097902ae00a80aa894b00542c4448f802a369a239c0152311100600a840088d700548be445d802a459a22cc0151ae5113e00a90f48893005486f4447802a349a221c0150991001e00a8006885b00545ea4429802a170a20cc0152771104e00a91f087db00548c543e7802a1c221f0c0151fed0f6600a8f7485b3005416c42eb802a0baa1bec01528190dbe00a866886cb00546cd433d802a264219dc015116d022600a8088865f00542354317802a2ff2188c0150ee90bde00a84d683bb00540ee42f1802a2072172c0151a990b0600a8d46853300542394267802a1d1212ac015199108ae00a9342812f005404b4173802a099a0b2c0151fa504be00a8d3280df0054447406d802a3492035c01507b101a600a83e6809f005483e404d802a3432016c0150059012e00a9208807f4b2c892401f8c6e3f7200ec141029e3a7200cc6132321005612a8019003a119c02584a3002a141c2fe850b2466269a00ac04b003e006400e847108ce00540268989009e14dc01f88f309f614544d3404f920a269c27d9147200e1dec4d9404d8096007c00c801d08ce005412a845100d6013c036864320f62354423804d120a01a41e890d908460a641608b3b062225a47d1830113ad01a600a804d120a012c00c801d08e20954228806b009e01b44c783d5256626541608b3b062225847d183011339013612a804b20f6234c43786df003e006400e847108a2013c026806f11e214544c783d52566265459d94d712c201a44ce406f84aa41ec469886f11aa211c32186df0032119c228804f009a0f4486c8423062e0a6459d94d712d2275c034c59706024f62025c01f00320074238846704aa012c4d28af721b226f491988f48097007c00c801d08e2119c00a8255095e4b1428d822b11e24364479401f867e254a00ec94304aa0cfc00e8315002a006422886370ae6254c30a900b22c22e4c2f7817f120e3284386892f127e1b7c959873912561184a29892909f624d200ec01d12861b2c650833f12a6185400a825500321144035806d124a24bc8b986df0d5e3d1418488d5135a1c5a00ec2550e8e0cfc3be801500d601a40368313124a45cc357801d00160b749fa901716ca23f412a801908a218dc7a288d510e2199c2ed86150c2e04bc4cf401d802a45cc35d86a70672007400f806d00de0b147ec90810e4e125c0c888dc80931294253401b831a3ee200ac33f009200540b2804b02c209540b984af134a142400d817111e905ce02584af02c209544de881902fa17f400d404b803211840b982e5095e012a172c4fb095e2bda0b9c4af1391059600a816104aa00640b2817d02e205cc233846105ca27644f985a5133d0b9647c84fb125105ce0b2817102fa128c0b082550e8e2974495825520f6234486a817325b623e20b9c3d5126905960248165103205cc48080491032128c12a85fd02c2225c4764173a066059612a86df02c200640b28461126a141c23f874d11a2435427683d3133e225c4bb4165a28a0592024c16104aa140c474851f02e605c428d8049003605960b2889713b23be44db416592fe3be44bc4049803214dca25401b92fa225c4e440158092006c49a8019009214dc281816104aa01ac034806d00de0b9400a803f11ea145c47984e90f1e235c8f991ff1202059447f42e58032012429b81c31fa1012e81989bc80930b9412a874705e223e40be834d009e01240258fcf1d0e3f1471284b1084223d429188f285e30b940b082f1095e23d2178c25500321b7c23f84e7258e18dc479846711f90b960b98161126a0954027804b098e24bc36f91b684ab09544ad42c1809e013433b94d684ab0b9412a8019009e0124025876d0ee214dc29e84c705e2410416042f184aa006429b877300d2013c024806f05e2113c8d6847a85e301a4036825505ca1dcc16e8019009e012c29b84c70ee21db4a94845100de0cbc049892b08f60bc417b890885e30bc44c08aeb12ba220c4c142f185e20b2c4f989e912de1b945a042f180da01bc2eb804f00923844097833705e227a4320896e85e318542c182f0865f23f4476911f120223fc47283370d820b2c77a42f7923e242c48e85df122d0bc64e78969123237ac4eb42e584aa0064024804b0a6e14f41b788e884ab09544ad42c1920223fc47588f50bbe23b214cc9cf071e269a01fc04f0096401200cc019007e0a6417882f7058201ac034806d00de0cec4d182e513b613ec7fe8453137645bc28f890285cb01ac034804f009201b403782e513760cbc6f1433b85e224a400c803f0532)) (q (ReplayFast.packedGroup 6 0xf142f840779d2e128c0078d611ace0ee4110405d99b6359c8bf8c6d001e358405d83b9020e1fe441888570f86134c9a684a30f1632da007c00f00ee359402e8d310a9a152c0508155241a4704088808910e61fa405a8d6b046a0efc33085aa816b009c5f980b71a8608cc2e193791a01022600780a1238204449068155011232dc8bf8c6d17e61efc05a8d6b016e4fb46a140b7891a14ca05ac85b001e028490684a300ee359405d83bf09a6359a050c00f00ba34c45f98cdb06b6350c6b69179190e0c2a044c00f22fe31b4018805d1a6201dc6b280e5017630248bd878b19b6350c6b384a304660ef42fd885d10b61fac41580c31d82170c2d28d63008a34046b58d1b03de4a82007c00f03763572007c139014232dc03b8d651ace0ef402e8d3101ca02ec66d8d5d038a312c007841d010631b405b8e970f62128c25c40779ace0f2402e8d31035e336c03b80b5011204cc0ab810e8333153c2a683b322ad04ce8bf804b212203cc0cc40b5806200bc6368c1b02a603cc0254089811235ac1e0805d1a6208d403b81af19b603841e481c91ac60da405a8131009603b46258041012902d605d938520c2312a044c1af19b601746988bf3016a022468d812d1ac604cc0e48233045a350c680815703de15a420b8bf9247504ce01981331e7234020e4c04701c202ec2a7854d0f0a20cc1ca84a9027335a40e48d5c826700cc0178d011e2e306a096c3690afe11340964089844e022205ac05d1a6206bc66d80e101762fcc03283b31ac60da42bf844d025a346c05a879f18f504b6950858503ea43c430740b58aa2153405a407780ba34c40d78cdb00ee04b46b5824b021d02d61088297016904b611183c10112346c11e810f86b6350a044c0e10176022405acc4b038a3572044c0450aa2153414b82110f3e1fcc3c287b1000202d203bc22300ee01cc0d78cdb0792017469885510a9e4244099813922fe32dc01080fd094631b408780311a86022468a8d6b1a360f04022812d10f2312c041877e835f0f2402e8d31017615442a781551a8a302407b8223196e028490691c122fe128c01080fd18da00c40878d43011234546b58d1b078201140968c4b01ae020c461412d8aa2314c1cb8d62821f00842a6854b021e35ac122803d1a02346c92d8293052e031c625410f98da32dc2d288890d6249a2050c1af1ab9017608783c9055a350c02e8cdb02aa351404b8223048235ac6808d670b4a22243f285c280bb359c087805d1d2e31b405d812d07d6101460d80db014104b608782ad1a86017474b8c6d0baa340407c8d6d0cf6365420a85fd105616946b5826924aa1bd409645fd9d2e31b405d87df0f822f349348c4b196e06e43c545d5845e170c91e93ee84d309a4636412d8176153c2a684db10aa443441987db07262f346b1812d1895017608782ad1a8601746b342ad848e175202ec10f079217c4251805d0bf60f041568d6a8bf702ec26942ad98da043c134cbf30aa2152c1d98d6304d2490c680426986d215fc9a583fd04d1017608784a317e6217442a87eb105620cc2d28d6b012e19e402e80650766170c6b18d0106d215fc9a5935124c901760eb810f0a9e1534156839500ba036c6b185c318360da478b8d008be3128c07c80bb02a6106404b8d431ad6359c37c83c1224e16922ecc5a527aa0de2087c5f1021e128c66d8d651ace0ef407182ad9ace088687b8cda821f17c466d8d6501c602ec2a8854f1d2e31b401882211896010415680fd021e32dc04185fa855b088462580411d2e31b401885f119b635946b383bd01c617646a180bb250602ec5f988270f3235ac11782291a020ab468d42218bfa306c04382211ab917f674b85f11aca026c2fe8c4b0c361e2c0cc461b9d2e258a2feccdb1d2e31b467c84150836466c6b145fb8efe31ea2f8cd6701ea05542ec8d431aca02ec2a8854d077a17c4832804b1a36088c1248241008a35ac68085a50066221c435882b00ce1e7c3cb80d90422306c6258293010e06b406345f1877a05542a7854d07960f0c6b58d630b4a221c419839527a2128c9b78d688bc3040400945d982ae45c22eac3c901f22f7a2e1c5510a9608022e0c24902c916ce2a7854b11dd16962a6854b0df208dc1e085ac820f153c2a5837a817702ec66d814f1acd02ee05d8d4302a2359a05dc0bb18da052c6b340bb8176323c0a28d668177041c05d8d5c8b3702042cac191183516260418577830a32da2bac6370c722eb22b9d381029e0504885456f8c6a4afa2a3c657092115168cd84988a5b1c8c1ea88928a2b0644208401380264c821d0c51707411446706917f24e1121e24382e90d790fa6ac3851085db44dc50c41b7836e1db43b882ec86e750841f48373092d144603892ed08f655fa14ac49b197212620dbc5151746144428a81b715d61ba49d9914d23c616cc51c8a37147628f4a6e873f148506de0db85150dd24ecc8a68a38836f196428a86e927661b2c8aa8a37236a128c3748575052a140c51d838f07a21b8c8f185971fde18fc27d8451036e290a28ac33f0a2a45349378a388a2b0bb428a83eb0a5a49bc09d85450d82151c27d91470dee3a8451388c5095652222a3c51124de28ea2a2d26f14810bb61f5852d0a2a14443b985311422553c04986ef15d6151c0bf854509f6542c5b682ed1699151e2a38b748a63) (ReplayFast.packedGroup 6 0x10cc215828080ef08d402383b5020e11ec20a807710661e1463c813d0a7a012c12186a2820f0ed4023854d0a96197c2d5886b10e6019c42d813d04aa090c635837918e5030e0458c77046a037401780ed08d230cc03f80d718e2030c92840d786d2047c8cd40c381ee3184931814f18e502ee63b823501ba15442a58c6504021f9c3d280c301da02ea061c5510a96319410087e70f4a1fb443587e3106631dc2a680c318e20ed403b85ab082a197c6ca40c38ab21b449a7855701772cfc619408b80c231845f585510a96022c632822d04021f941ad87d918d631e4125870f243233d462e408b879215ac045862504de4d4c336860e81174d2c92a836d1879018629e8c788073153c2a683b307250036007800d00720a140cb8beb011630cc138827904fe31a40308c72811703cc2028271010e10ec21780cb1b2a48cc327808a80c3035c02085510a963194116820118ca00cc20280f30fca01841b48c71032a0ecc630814f0f2901863f188330fca3194019927121f62fac1e4854f0a9a4bd408f86d12a02018463883b307261e5420a813d08523652030c3710b62191a01cc19718dd004e1ad8d48801b003c01c84a3001a041c2a8854b04f209fc69a8d07045a17541008d490fd21efc92c811d177e3252006c00f0072128c03084050792046c855800d010e09c4142843b085e365c82b9233011a488a006c14b01e6063c1e485510a9609e413f819501861754009800d023a1efc3f48201045a32c40418c44802702dc01885510a9e043400980fd01fe040405d410d806215442a780b70bc232ca05dd4bb18f902de0228043008230d46238c2118850186007827f04f206540c78d0f01761fa43df8ce9269a32fa01cc00f007202dc0308107006215442a7819519c2063c65d8101269a1ee43e187c50f9e1fbc40f90d3192a04346c092fb189e0104087410d8d2217942ee868b09be13fc08695490a19043e0418012820f051c0ca8ce0818732ac61f8c63199501860798405031e09e413f819500c2030c65f40618aa2153c2a6854b027a018403181470292332c66b820106221f8c7758833072a338a061c101023a1efc3f48d0f017715442a58201045a34e201cc00f007202de2a8854b031e06546618ced269a1efc3f4827904fe34ec6898057845a080201cc00f032a003c01c8ce1031e32ec080933700be421201cc4050792003c08d90ab0072015c28180b71b2e10dc7d440b7801e10140c79365215649c42a6854b27d23ea4336864b0c92229c05b811f07022e145e884fb178d02de2f285dd0a9a2ef45dd904d1771015e0078405031e046c01c93652156150c050805708ce19c433a808a80af10141e480571b2d028624084f880af026c22886910bd617742a68af707ee20ec80a80570cae194c32d8bbd29322aca02bcfa9001d00e620283c90136114400785e50bd6177434585f906d64d4c8e6811f067e09fc2418af72a0202341fb859708ce210442188c7114a1cdc3318bc0801f003c647803918da03fc6b38057180a1f1c0078c8f00722f4c63640778a9e15341da8392807300e46b3405581f2106201cc057014201dc6b0800f191e02ec5f9854d0072306c02a8cdb01b6016487b81d91ac60f043eb87db22920da46b5812d0f3e44341f5934b1a36134468082250dea374c6a140558072306c2bb805700aa003c64780430aa2153c08180810f021f1c602403980ae003c647818b196e00e40c88cda80af128c02b40399a56017c01c40598766162c0444057814201dc6b0800f016e323a02ac0a100ee35840078c8f00ae016402a8d67108a128c05bc4ab095a35a47c68d62814302846b340b5877a4cda050c0a119b6359405b8c6d001e323c05a81030aed02d66b280a119b602dc63680c3189602d408381850b3632da05ac00f191e12ac05a8d68820f003c64780430aa2153c60287c7021e1e02061cd650142336c05b8c6d0186041c087c02f0b29041e06c80771ac2003c6478043017615442a78781020e1f1c20a841b0256358c251919a818702dc2c48c6c816f01dc6b0800f191e010c01880ff016e35a406184a3095a02d46b18c4b2336036420a810700fe020c60d8187196d041e2a8854f1109030e0078c8f077a1e8c3e6885f0bf502de0078c8f01fe0ef425590f28143359407180a118da003c9af8c8e816b01dc6b0800f191e128c256932b1ac502866b281d70a82038c1de80771ac2003c64790f7094612b46b1932b2336312c20a80a1220e1f5c64040a1a43a4d840508cb68113153c2a684ad072901de6b3854b0a9e23bc6b3807719b620c43e1800f191e02240ff8c6c8143062c60d4089806a20a403b8cdb011232dc03b8cdb0ff21f640078c8f031633d460d40898f8a003c64780430aa2153c8698103055e12b43bf8d691ac6020c0408c4b1836110491a81cb1ab901de41887c3001e323c03b925918d901de4148035001e323c02185510a9e06440c28c1b196e017604081030efd003e05d854f0a96003c6b0805d18da3a5c2518d670772130c1bd405d80ba302465b8101001e358405d8d6724f216ca02ec05d00ee32dc0dc8c4b001e35846b383b919b602ec08387f906ad01de0078d611ace0ee466d807718da041c935934c80ef003c6b08d670772153c2a6854b1d2e128c03b88351ac501de74b8cdb00ee03840718d311aca))) (q (q (ReplayFast.packedGroup 6 0x34da009cbdd00c6019c0c98d7501b600bc0a180130fc620cc044806117ea04b46b8408980ca08bc0448bed025a3422009c013045e3412033c04100c6064c6678bdd199608bc5ee8ccb0aa2152c10087e300ba022a031c041079a303c11f8063180e03dc0ac804a80c70104607835b182603e433c823b183d010603180b700821fd41ad80670115027e1008caa811706340c98ca680cf00bc02185510a9e0204081878680c7018c1778c130116019c01783cd01ee012c1228cfd030a043c658408b82b2019e66980db26720634658406380821fc43f282290aa2152c04b815900c609cc1008d0e80c701043f887e50452004e0a1867901f215442a5827b04d609cc1008c0b19962fb401780db00c234241b486470afe4992008c5510a96309401780111a92004c69a809702a6056464a8ce101b6018c691822900821fc43f282730402341a031c09702a632546bf813d0cf235241398d07045e01846be85f50e02393a020c22900c5004e009804080c715442a682128027004c008c3cd031a0bdc1258cbb01a200444468c94802301743d092668013003c00680390186002469a8d7f002201060c98ce08023360c1e08235184a15342a5814f008235240c6815b197600442d686f5262a4c4c68a8d23008a3482020c14f0782309406e802f05f616940458067020e22240208d7d219e313c076843522b24c7465d4009801e003406180390012304c031809f182e02de0c9835b180d027e6098193185a08d4603814f01c20a440e24063801a30a2004c00f001a030c01c8133035e00246a7818d032633a46ce8d39197e08d42a6854b2616018c18586f50b5a004698e90cf111100260c98009031a004469e8cf3198a03740a7930880230f040088cd301b604da008c3c10a9a152c11a8e9709460a442d693d509a100261e4819302a634b46aa8cd7078208d405d8009009603b4623845b0fba047a004ccd701ba08d405d83c1005e0f242a6854b00e606e42d5865f023e1f643ed90cf0022498c00480b71a96027c1f58556838b0f042a6854b0b5a06e64169282835f06bc0c9818d038a06e463f946f18f906e606e802f008605140dc8ca7057e33120dcc1450086037401785510a9e020402e81030fae1e0464081b919e507166698cb11912036c640805d0fad06e61e082350f2906be0c98d39193633a406e8141031a32fc0ccc05d18f504ce007800d018604cc01c414786b63222099c133028e05260c98ce8828f06340c98ca719e6334c2d280dd1112433c933413386b6075c17d8d391a7a1be411b813282730d6c69c410f810201142a8854f0a9a08940819454818700e45c180c3021e305c2ec8c28821f064c0878273031a04e409986f919ae32cc05d930a827308dc1188cfe82670f042a6854b0b5a20b43ed85d9023f335c06d8c80821f064c67480bb031a4c2c65f410d81b601fc0ec87d70fb2441c8679361013e10541f591ee811f2fc41b48435270a155c251840307fa34ac153808f1965041e6a48c9500860f0404540c3970630b46aa819301850176021802f0aa2153c02e40c39b3a33cc0a8818d2616331205dc14d029e353a051c19319ad022e11b92f70b4901de0c98c0680cf0ed4023854f0a9a30946a48d7f005e08dc0a885a5110e21ac4198067072a022406d84a30952325467088751b0100e601c8c6e80c3010c256819880732fec01783c900720e1c0308c7118e6028c05d807718d201bc1568c611142317406180db00863e342518ca3129e135463b4077814643ec639837f005e2fac06e808b18ea10c47c6924920d2128c62e8043028a01dc4a78c7680ef0fac5f5857f00ee4992045c0bb0146140c061846107d60f248cd8ca3061e319c0838c3301da022c5ef410787d615442a6829704224efc3f840bb814631cc1bf83fd07d62fac63580bb18d2176463b857f24ca11848cd91c900ef07c403b40c39a5e11848cd40bb98d62fac05d85d918ed02ee2bf8f5e81470dfc05d8c77046a08c405140bb87fa2fac2bf9265017609ac63440bb97d608b41408c648117090c03bc07718c9018601c838707fa100c5fd802f008e018463080db0186022c635814d017631dc1da823700ce21ac2d28c7281770e1c20183fd0186022c635814d01b6011c0178c73076602ec1ad90a318d21bd426a408b9066036c1f583c9011631dc083847509421c3c63c410784962f7c62e8c7307660222061c3eb0fae1e8461b938d18be30cc9e480ed235a33d462e93d3064a392a045c3b5008e0f24419879f018631a411a85510a9a01dc632808b211203b46338c3301af0a5c10840c3855a31cc0448c5c8117090c025813d117901de2a8854b00ed018601c83c917f615442a6854b01ee0184635806f08b205746348c770096345411a83b50486319c63282010fc61fb43cf886b04220b2c2d54061808e0ff4201854f0a9a018463b8c730766054405d808b10660e54254853918e902ee119822f014731a41398c64811700bc5f58c550f0a30cc06e8c69054e10b203bc2010fce1e9405140618bb231ca01ccbfb079201dc634803923de19ec63c403997f601dc634806118c2036c20a80f917d6119c1398c7318ca053c0ec87d7011620cc6358039048e31c416e85590856154a045c22f0aa2152c3ec87e5040101de01783c917d603740458c770176030c03b8c7101ae) (ReplayFast.packedGroup 6 0x12b47da8f8d078a3ebc01a83b900623b94009800d1d0a05040218c8127024ce43ed8223221a013c26d83031ee100c60c58eba8027038c7db80e101b603540088f3b1bb2388c2308038802335bc07080db01aa3cec6ec8e23007a4c641ff8407054d0036008800d0a8500460088c091d75004600680111f7e3f047dd80131cb6077c8bf402983223762009c11b24d21f0c050881f006100467dd800d1f82347c75d801125aa502401481131cb6004c7df92690f86207c901803187d613f2009c00d0a7d004668f8ebb001a3f040d68e231d2e396c0808fbb0296020c08e87b90f9e059c26f8fbe801b00c400680111bb2037c02a4011801a004c0088fb4802700c40aa81b127064e44711802901b20102008c0111f5e00c402c8f7100a6064475d8e5b1f763efc0a88ecb00a9004601881b100b23dc4029800d03223aec72d81011f76004479d92690f86217c0aa85391f6e03641bc8e231f860f2c07540119cb6014402f8ddb01ca388c7db87bb0872529a006cfbb006200346ec819100a63aec72d810100b23dc40a880111f6a011c1d9879b046608bc79d82751e1500460298ebb020200c407780591ee205440aa9383002207dc3cd8223046e34447e1400d80b23dc47dd815100a63aec0188155036201147da84bf00224e4443a802901fa396c9248fb7001a0fbc7d7801300661e6a022c0591ee23eec0a883b3005e011c0228ec10f7e014c75d80310362493472d940909460172022c0531d76020402c8f7100620554119823700663cec7e18045012e3eda02ecfbb0766011c0178b8d1ee1016601881b11ade13043538fad03624b4460885190659015e06c80558a723eda029cc09006101161b38fae8063015401891291f5900c602b8fb500aa3b940228f71029a3eec00880590882071c99591f7246a50247d78fb71bb200c40298da480b3015c7da8fbb00223b9402a804503ee00c43e58fac80af015474b8fbb07663b940238055008a396c01894eb02d63aea018ce5b00623eea019cf71045e00ca018cee500623dc41ad8f3b029e20bc7b88229045e3c6478581ef210e3eb2019c0331e150156772804509463eec25f8a5b1f69011607180db01aa3edc6ec92fb1c4500461de8011008349247db403d810e039c01e80c70196306421c8fb51f8201040c881ad1cb64d6c742404181ce021c01e80cb0872150a01ec03d0c4a155c7da804108723f042a18191030e396c75d8fbb076612a499b40418c4a155c7da803900160a0c785822d01ce48d46ca80451f5d00f612b80390016039c6b78289087610bc01e8faf00823f0c97782350aae3ed4022cfbb03be3b94070814f01a5010601c800b079a09140ee8daf1dca04f4070835b03b23dc43ec815b02ae1ac472d81ff1d0900f61e48d9525de488c2b593528073039c6b7827504da09f4785842f26322ab414982d705563f0c6ca85571e323ebc7da81e90aba48fc94440339ee208a411b8f1917ba3f0a009c04703ee4cac7da401187660ee47da83691f5d003610e924c80130034007803900120044009803302a6025c01e92ed1a5900f6019803d182e028c0a98045188e03b40b2824519fe0104044404581ba15442a6807f013a1e943f387f3008a33fc5ee80671a2d01162a8854b00ad00f60a992ec80670f342a8854f0a960114021803300aa00f40c682f708b2329c0768c07010201740818c3b005e1e0c3f187b1277a333c5ee8057199500f602a85510a9a152c60b8cd701ee056401e81651a2e088c1228cff04021f8c3cf805d042232cc1498297034e311a02ac0551a5a335c0ac809680ab056c22c809719a500ce02283cd006601646098055182d01661e6805900e20bda02cc0db02820f3469686791a9e0434623808f1a9612b402c40338aa2152c0708061006608b403b804104021f9c3d28063011306346594063879a063417b80ed00c501de02183cd0aa2153c60b818d02b60bdc60180ed02062fdc04187810f5e4ef49b18c0e80c30f340308be9182e302c17b856b26f207cc0158493256e1c1c93a4061831a0f340308cb3195601dc17b856b26f21fc4076802b219e30e495b83eb271901de1e685510a9a32cc65582f717ba03b46578c3900cf089c06b406180ba1e8498e4045879a322c5ff818d02b60bdc22c8c7d012e03b463f8c89186a01046418bdd1caa3212020c5510a9608b4929931c802700440098041008a064c63f404582a6025c022819319a501160a985510a9608cc03b81930292022c0a8804500c208043d48be2808b0f342a8854d048a15ac9bc8bdd009600ac66780ed256e01146908c3b07d6492a030c193199501060208bff02a6025c1ad8c1280830534020806102a6025c1ad818d261632c2030cc850452051c2a8854b00c209cc1008c8280c315442a687e30f3e0844149842c80832f74020806117ba320c02085510a9608043f387a5263a063463e406181b615442a581531eee03b4030818d04021f9c3d2931d00c72cfc61c406182a6025c5ee80b6808308bc0448c8302a6025a009c0110082018c0338013028602ec0c68cae8027004403180670026050c5ee8061011202ec06d81d90fb21f940c685510a96027a05dc0db0331018607c86790475004e5ee806700c6004c09c808900c20d6c5f7812c816f0d6c67e4089845e08cc67e406181b600bc0a1806106b6)) (q (ReplayFast.packedGroup 6 0x34e14392c9174e096ca5590892a5a034a03fc25b11be00f4a55805b0efa471c2a1403d84b600f434f86af0d5a0cc48d3807e81a713a47ce409d9f4a002a03fc03d174e027c3aa8542807b2e9c04f8345050e43e4953825b2956444483c92c90e5a034c19880d71d7e05e406d80e5007a0614a96807f00f601cc1019181005a1ffc24284931b760dd41d484151e2615b41648dff06b2385203fc25b2956035c9648287174e43e4953952d0b9e41e4888809f01a60cc40728185007a0d1406d872d210200ac3ff849301d619ac6dd80ed1cd201fc7788f4b07760d641ad8f6680ff00bc6f78e33212e1e9404e807f1e264e046ff40ed822e0f142a040eba30245ac72280752179039606b81a303c6171487c825b050e4b245d3907900b64444a55809f01a60cc43b080d70346069c29e844b068a036c0bc817d254e039403d8245040650ec24583a901cf03ac0738e1901c6037c26b8f8681cf039c79840eb81d2386452340e5a1f2096c14392c9174e41e488894ab013e034c198876101ae068c0d3853d08960d1406d92a706de42041d6802b0ffe028c1d580e481d30e7456640e797663b9c27d84f481cb3c4c071c5cf1c32037c5cf8fa081bf13a458640db98121d4a06bcba7102103562d1849881a70d1435386bb064e36343b090f90ee2067c29e84970ab211149058e1a813f52848dc40959c7e2a02040caf70a0e292200ec77b003a02042a4401d803a03543bd847908ee19e420c91931879020606a801d048e1dec037815d231e0202027c3f119b9007600e80d301aa00740ae877b114e1a14938825503264bca00ec0d50dea16dc00186cb0ef619f405785490a8611e423b846726f6035c14a815b05ee013c1f68d152abe0ebc1c48025003a193c88182bd03964dfa00ece971cda088c32f80cb25e6065c0c6866b003a025406f809f1ea238c47498de101b63c8a06fcde71eae38f474d8f2901b70a5c822409f829e429a04acf011df606fc735401d8cd6007404a809f1b7206fc6e2409f8cd6025406d8de9013d036e73281bf1d91027e33583b51006027404f87a5037e20b476285ae812b37047638e031d8637a414b8802803b39b400e80951bba3a349f58ebc803b0ed400e938081af1b2c30f91312662013c93840d58ef61c6c38c92710b9a0354092825481ab1dec38c85cb0a920dbc2e68cbc81a7172c2e6836e818704a471340bb8b32450a05cc6e11e7a234c2ad94f711b2209446a8871115e199c1b0895712aa053447040b78a3606ec3b240b382c21a6a054c77312b1028e2c992e10b19027e6f68e64811f0ce419d408b8e4a1b9a044c7251221021e327894481070b2c431408180ea129a03bc1271be9019e33e840c80cb1b84402406381620f9a01ac6d1006900c603d803080c300ac1cf405f8e5202a202ec1df03a5016e396862e80b30ecc26440578c1612f202ac72d090d014e32f80b280a318545c3404784b2257a022c50b0d6d010e3c68dc28083190c7d8403d82b6171201cc3c320d500d61c28429295900ce7bf8fcd0df23f52018c6d1070a4dcc2b8401388ca309a008c51929f500360068e850026396c09f80ff1f7600c40198ee50022489c1a99302806700c40688fbb001a3a140199227095a3ed401c8e23265e4e0c01a4039801a00cc9138057006100d600981a0806300c4019c00d1d0a004c9968e5a80633eec0068e850026396c07f813f0086128c91384ad1f6a04743df8031268a4ca401a8fb68063003474280131cb603fc09f811d0f86217c3df884f1f7612b47da9227094635bc03284db0dea00c477280331ee252941198229078e3cec78c843d026a393c151866e80670194111815d00663f0c11a85a91e7603d478885391f5e3edc8bb8fbe806705740068e850026396c07f813f08b20f1c7db8c5b0456388c6ec80b91f7d00c60068e8500264d7c72d4029876220da009c013007200347428103007a00a40198fae805300c47db8029001a3a147dd8c05267a489c7c68fb48067004c0c88dd901023efc01e800d1d0a040c0188fb700821e843e7803280830fcc0188fb70052004c0068e8526aa4e3402d8e2302563eec913933d036a47dc7da403d8f8e1f440068e85020600c47db8013032237640408fbf0067059c26f85391f8100c6014803d1d7600c4068801301ea002c0748e2301de37640178fbb077a00cc20a807508363ed41d1802b00e6010499393bd0526086478c4041802600c40778dd9005200f475d80d101ea002c0748e23005e3eec1de8033082a106c7da919b1f5e36cc35c87ae806700347428103243a1ec43e493cf267a08d41138fb51f86418c78c40319f760ef40068e85028a00f475d801302b2010c7df80311bb200bc1f880df26d21e943d5910d0f322144111845f0096134c26d84ad0b523ed41e38fc28053004c014800d00663f047dd84a300263a140c28ebb02123efa019c00d1d0a3eec0a284a3002600c46ec85391f6e0ef42698857219e00cc01c403d830a004a01cc1851d7500ce04085391f6e4dac7df40318322004a008c0e301aa3edc71184390021004e2a180311bb23efc7728013001a3a140a08fbb0a9200cc9e48ebb1a564e2c25184ad07e63ed401acf8d1f5d00ce0068e851dca0504711807f260d00c62a48ee50026003474280331a5600c2019c5431f7603cc0068e850946) (ReplayFast.packedGroup 6 0x2d0c56c802f866e1b0417083010db6177ca7885e31016208c45982f506be0d7482d80e1046a0f0442240098ee21db43b9801300ea0024507876d002601d416887710ee6288c004c5210126077c29585410616114403b800905c20c0436d82d1005e0a4c31d824f022e0b2c4418b35101e2cf4368820b0ca21bbc93f859328762334970842d016e3aaa017c30116222a5c1a3947f1ef6141458f400995ba0cdc30a9125118e22fc438948700fe00bc2f48635001101fe30a8337224a231c42085970b422b5482884bb06ee0fd4566407795a60b4459540758ee205fa004c0930a4201d41a3948101da0ebc9388b5706ee046c29681df0012150203ad04f153617b4296401380261dcc3b6877100ea2bb4565817f0602024c29081df0a561504185807728fe2a14165888315ce2bac07680b700fe3aaa03bc30b0a42077c2a0852b0602024c03b80ed068e2a141658ae515ce2b8c2828f3300ff03e43ce407783be0c042908aeb110616745428659068e520412b80e724e23b748628f7d1ede3cd474b818d208501d60098a1080af05bca1c404f833a066c0cb808d093100fe1ea838f0a0a24f496d402f8c2a00fa010c63b0c722a22009c01302e2031a009c7711e2600bc010853b0026013c8e0920d18120444378874b0665013e0108771061600bc009853b0a7a214c0278e5f034d013e0c2927f02ea0624132845d009e131c03b8e1914a5013e2c08498805f077c010c021005e031c02b80130ee60634027809f1e5e129432b95310a81015e009802101be031c0b8804f02ea05e4009802f00ae00843b991f50672507c35386af05ce50dc50a9531093e3862027c02f067243e2017c01310a6015c01782930a32147429b802100fe3b646ff8ed51dae0ef4040933f1cce013c03a8e4c809f062c0278dbc8103008428c85210f1604940af407f8a321484010807f01021e2c0af4081824a01fe01782930a32015c0108013267e39a403f818b031a375c4338e1680ff004c017833921f645b2017c5190a6e015c01080130ee6031c03f8081267e39a4066802f20da037a066cf4d019a062c0c681d91dd2375c3ec90cf15923de2066c0cd01e244d2066c0fb031e3cba017d33f0096088c01790fb23e900be7348f4d031606341328ee91d5a3cbc6eb8dfb077a00bc6f79380810348047978081031a057a040c5190a421e2a03fc02100263b4203ac0ff21e612b42a28ed280af008400980e300ae14dc290851d0a320484445916b019e03344a38e69004a01d49998f3f19aa098c03f808080af038c009810d021e150402b913b0cae528a087c013021a038c3b9876d0126074498c830501c60434009927f0de2060430183330d7615042aa84c4821b0084071801302e24f0c06f40e381c643e48f0810d018d01de03b8f831cee12a4739410d831a49c2073c0e72026454c2eb40e7879a1502071c021018e1474060801301bf0ce479740c78026214a040cea51cce3b4c77b8feb1dad01fe3d98dc680431dc4185401380260d141a1875b05821294087401380fe0d141a187550eb21d6c3b987290a7a0794040920b263e490406385f9004a008422291c106860ce4009844320da1e741d340818a7a01fc3aa875b0ee61db43b884a501c607941a2834305823afc19c917323824a34221809d0d4e1174836879d05ba092412083a9250a0c2c70c80e701be06447d080811cb1038e1a287711e2501fe3b88323064e044c1858c090686069c0f281870a7a0ca40bc817d068a1d543ac875b0ee63c4c03f84a520da08ec3ce82dd049209040868f97286a07ec225880109160ea4071411382fa0d141a184a50225045e36186db2aa1044e3ad810f8a821144086c7710ee61db4511853113fa287c50c8579142504268bf8108811b02347d44109814204ea083c3c921a24d4a081c6eb0b21040632f906c81fb16f403c80750caa48ac2248399042e00b207bc70f28cd03be3b98513095d014e1a383450d821cbc30a805301de2a845a8896d12d62d5431d82c705960cdc0418823113a515c77a862d060e2384a7f40ef868a0b4457440ed8a4249fa075d1a901624332072c30b1f3d036e375912281af40dca8f40d58a1e1d948bf80a081a73ce49a5409d84b601fc1988013032243ea04ac15d1b2102067c78e1f1cf232d47c3407f830e004a01ec171033d004e01e801302ba016e46f83088027004c2a0403d8026150412d94ab007a01fc1439111174e4b24844805b048a034c06a818502e5016e94d9465187a0614198403d8a7e004e03f809d007a004c29e871880270a1c964825b222252ac01e80f711be36340ae833100960614009403d813a01fc39680d728ca2b0c03f809d04b6035ca32833120f24a6c27882872592016c888803d02e2058422881fd0d96125c1bb80e501b60254040939901d60bb45e440eb87a60fd441d8861173a2c5a072ce5d012a020427d82ed1659036e7818f9b1eb5035e46f918f03450276143825b00fe4b2404e854301a61aec198817100fe4b241438245079a096ca5585d3222200f404e854301a61aec1958ba721124204751855709ca0d42069c2450e5a1c0a04ec3cd048a0dba040c08114a101fe03f9271013901fe01e825b2956016c3be807f013a1abc19881851b61027612d94ab25920a1c5d3807f211254b42e7803d00b6034c3be809d0019)))) (q (q (q (ReplayFast.packedGroup 6 0x28ec0ba8a6d14aa28b4360854d205a0b8434e403f833228ac0178a38806700a432c93f9001249bc0bf87630f1252a40198aeb02d200bc5174033801200a4113926f142a00a432c93f9001249bc0bf859d0ec6452c29392710d5a1a7c24b82270f1248c4281872907aa0e3c0198ff502b231342e781fb1eee17042b380c8806700240bf854908a23122014c00920b200cc6d1869f001240c428987890a4e089c394803f005214449188fc91fa23bbc74481410152251c82f8f1f023a017c27d84711f96030c3f040a98052002477780331b461a7c39490310a4e192c2888e8902823f44113878924623f24289803f001602a407081d90fba017c78f8239043e3c346068fd480bf047427d8a291402083452540298066368c34f800900be40c429c822724161e2429392311c4e3f247e58e8900523f3201fca5f14da295491884e28067287c00490590012037c01f81e520da0b7493b806f049200ca01fc0df007e00242a1854901e6066c07c906d083203e493b842d006700cc0bf40df8012002c16589fc807f002401f80cf0312037a079c00901e61524067819501bd03ce113853901e638e401f8113032e1262089c009240a037a01fc0090f12149c2a482270a86148408d8513019e42cc4d0845102c200fc089807301f2086c24a41138012149c2a185130a42089c0678789134215242288161007e00242938789044e0b2c0059277022500fe5028a09140e00fc50140df838e0032046c08d174d016673a812900b23fe2067c0090ece287c00487670122037c32891ab0a06027406790c9022e129450b8a13142a2864432911281bf0274067809100121e34864876701be12944fe82cb001654c42a481e524ee05fc6df86c1142e287478981f71429037e004876714f2024400490c90ece296408b8a6f013a2994282878d1416033c2528a4d22263ecc51840cf80121d9c0a140718d4e1c5438880712b0e4bb417b81e30339027600481211d29024600494a90ebe150ca5483450de248343af800901221ba41858f131cf63e8c2558f98812302441a194a881231bc454586f1001208a43af834501be1ca43ae86ef013a189404890730ba2033c0a58e091e4a3cb42108a528297298c1068a2a819f087c82f8276813b1bc437486ef04520d1404e817f15a229944418b18813b1bc437486ef001208a43af8191153a2acc55b8ab50d820c0430a80cf28b2150c16288b3013a230419a912481bf1bc454586e902fe1ca437886ef001208a43ae875f068a037c11581ad02aa220c0a5422b8de21ba481786f10e521bbc00482290ebe0d142a38af70c3a1b043ae80df04562d6c5ae82cb019d08ae39486f10dde0024114875d0ebe0d1406f8b190de2220c58d40df8c4a346445a80de8453002437486f1061640bc7bf42278012367a112c4ed15cd088e3628ae884430f4c27d88c91739087632494251b32163c8cd83ae8433146ca72421383be150a108c00920b1016e38b805b0e21080625d820729ea0e14092804a83ff07fc74c86fb1d3d07fe0ff900309623f920ffc6fb238907ee2e08f77057107e6365851b232a314478885c90ab107de31c92ce813f0cfc04f41f5867e161a0f9c33f0ae907c619f88da83df0cfc4a441e9867e252a0eec33f0535074e19f87b483930cfc90941c7867e3aca0e2c33f17b1070619f8f30837f0cfc89541bb867e44ca0dcc33f179d06d619f8bb083630cfc4da41af867e2542049c33f012506b619f8b60834f0cfc54b4199867e299a0c8c33f1571063e19f8b6e830f0cfc5cc4185867e2c420c0c33f16ed05f619f8af082eb0cfc538416b867e2d0a0b4c33f14f5059e19f8ba482bb0cfc53e4155867e2eea0a9c33f1789054619f8be482970cfc5e04149867e2eb20a3c33f1741051619f8adc82870cfc511413f867e2c7a09dc33f165504e619f8b3c826f0cfc5274135867e2c0a099c33f14ed04b619f8b3481bb03746bd405b80b61c2c2418fb9031a065c0ad81a509ee45c4866412b85d200b202dc2670e561c143858fb90906056c02d93650bf245c40fc405b8e163ee40ad818b00b500a6256802882530efc1e091d48243002428c8d5321c214a48d585f30c0249842c081e50a7e126428a9082823f1bc4004851920dd047619f8a32805300a441c8672823744ec9058548822f00240be84f282270cfc1858f7f1e623b9c817839d0222045c0898aeb06aa2d4a08bc39d15b1044e165817f09b22b5a088c39d1505043e0e082c2821b05e48b940ff867e2a0207dc39d15a903c62f7831e81db090492b40e78cae0f5a027d0ab009d038e375806081771b7405d40cf8dae033a066c0cd1489037e233888126ea446a03dc07b00e611ea067c59d0add03360828a34818f0ddc22886cd10ee176a05fc667029a18b447040b782de026605f8098813f29c42778a80812700243be408d8cb2477c5db408180d253d409186d1005a01a41c0849680ff01fc046850f258614f429183e501021494084408d8a1e02342a0850f181205a203fc08d0a1e01fc0b4408d8a46143c3b240818a1e1224a6784c714d2150203fcc090a8501de2e786ef2a5901d63219162802723341d340098ee21db43b98013001201d2008c6db06020b8436083370bbe53c42f1880b104622cc17a94f705e632641ae835f20b6049c11380e10022270c4a740759682) (ReplayFast.packedGroup 6 0x40d406440e18a0646b46204041944a017c30a8a1501c2298c0558a610b32010405740e1944a017c50a907b11aa21c40709051070e165c8fd84512a0d03865128a1520f6234446080c9943602be018911c80bf017c51240878c2a1cf45ed405f942e2854043907b11a2230446a850b015e284c229954700be2872057cf1d0123284c86c8a18810f285c50a907b11aa2344460850b0a6a284c2299547143a0b0402fc8710d2e165c4238c2b071618540e391252a4205fc91589fc80931b64a4c80310d82423c82d91dd060221f43de804919320f0411a84ab01c20b8a028d08f14d9012601893dc807f0244864403180a200fc19a871f094a02bc018805f02fe0c2c36086d5009213ec074808722e611ac16f809315fe356475b8f4509c2460a024c0af00a205fc02f8031007e3fec043830b1d7e0cd48b9846b01263e7c024902f03be470428b9214810f01440bf8031015e00fc252816102e20324509405f81c600c40578747007e129412d8051066a05fc02f8d3f0daa2b340748afb15ea33448ba85090c8654e457f8afd0dfa234c31285970ab6021a071c031015e1d1c01f84a500a20cd406f817f00be03a4071405f80a205fc01880af007e0cd486c805f159d038e36084a515ea142432186fd00db165c016c62b1d7e00b202fc6c121b213ec6568a8904c22852018c0af0e8e00fc75f805100be0cd40bf8ad317661b040368b070c860a84469886f20b6165c071862b01be00b68ae820700620e041b7802d02f250e2071cad3160e190c15088d30ab61b543a3825b066a2c8c6689175164e2c943128087843a082c84482f305120b7c16b947480db02bc02f805102fe1d1c01f8335010e2b4c75f825b0e5a18ac06f806d05ca04bc2a98b27164a220c54640df8c56096c1738265040a238c1549474810f02bc02f8051176600fc252817f0e8e3afc12d872d066a2c8c6689175164e2c943128401102a19349ca82d708d604bc1ef818b2346021c10b87570566164a064c6c10c3a436427d883f234a436c23e9137143a0e8450a40af807e129412d805100be0cd40578b2d0192024c056817f160a474ca0a830b15be1bdc462886f20b6165c06f816122e605cc3578d1d040215649c9956081bf165c8e984a5160a1bdc45f886109f60f4c75a883f173a41540b8847d1642140c1008109299e5582064c03f015e129402f8b2d00a22c14a0a830b0a0102be01f84a500a2017c04880cf001222548808d530a060c2c50c80c9015e3e7a064c05102fe03a48a3902e815b0b6c8574051807e014400e80ce80a300fc252805114260144512805100be286402886cb015a3ef4281913701871c744c540ad80a200fc19a908f015a3d1400e8a1e815b436434986890dbe1b8441f816102e62b4456b83a1159d0146365803f066a05c40ef803d251a05cc0ce8497024601441c080a70059014619a86cb03be00fc0b8928d033a048c0648173092e0ddc092803d01360984061805f28ea02b416f86af00e207e43bd805101c6037c57c8d3f20462bda071cb21165a2cdc86e8ade81bf017c06f8735118e22fc420901507f6179c1e982a115a5037e34486c525ca52645918b170a0e3ef2064d4d50825030e01f84a50e62017c01f871f0186032419a812514262c1457c8ebf04c205c40ef8057007a51d4543928d159a00b405682df1a3a15f4370838103f2234c0e98af70a965322064c05f007e3afc00e833509f62cb45938a1904c205c40ef8057007a51d4546928d15a600b404d8d1d0afa0e041bb88d5164621045cb8d89164a038c58340c3807e0cd4365849b02e605c402f8a19015f13ec509405f807e0cd4133404d867a1bb428b854103be0e6c1b74049a1ca3c1201fc337066a1c7c11280491cfe18540268ae107a613ec02f8a850c760b2c057957d007e199c67b889f113a1a34344868b04461b14360902521aa20f4186862b02fe13aca2e83f5049a172404d8377051a3b8c82582dd0b2e2bac06893e124ce49ec62b403f95c2114c571831d007d02be0248e7f066e017c5428225009a2b8427d83b70a0628440ef946b059618ec30a866719ee02a644d86892961017e19b8225009a2b8427d83d3009239fc19a81b703de18dc1db85031422077c56582a123662354111862b0a8211441fc404d83d20cd431880b100be55f43948011001208440549493054a0b4c1ee804d022a0dbc29c8f1a8153017c01f957c80bf0cd402f948d03fa524c16280491cfe18dc0588615066e08949148ae30a12412481d88d50e6221ec43888af0cce165c2289051081653cc618405f8162012473f8615066e089419a8a85059648a45718509209240ec46a873110f621c445794870b2e11448288565081644146184049809207bc19b822500be05fc057867d15ca2b842838fbd215a16dc575405f866e284402481ef0daa1b043128337044a0cd402f8ae1280e48a405884710aca05840b68ae3255207f41be85092a060ddc754820511aa1ccc9cb8c3080bf077c02481ef066e089486c8ae308ce147c2a04049866e0844508403f86920042019c467242100a612d862b0b9242949fe40118052002493787291d0600240148763295219649fc926f00662d04518815d002228fa019c0090a4e00a43b1869f2296089c3c4923124de1ca428894a90a2606ec369865927f205fc01f80490066)) (q (ReplayFast.packedGroup 6 0xc406e80fb27e24f9446886c511821edc27d80b915d2001c57040b980624f9406e93f111a223043db88d30ab61b8434794f711aa21c417e82ff0c6e185407d86cb0dea0bec49684df017211448fd86670b2e0d6c16787190e2e3bfc37583790782000c84540b981ba00c49f888d111821edc49684df02c240ac0788615154e4f9436284fb0d1e18dc07d86cb03be150428f820522120494091800725ca2c2458b8937013218c405880b9082649b41628a57211a513c2248b2e840b00c49f286c50d1e18dc30a8afb15ee249c57a81099d1e02e452b8afc81bb077c07f80fb05f61b2c9198b2d217e04ec31b861500622b4c37093e505fe0bf44988ae712664b04362900b1076226c59185ef04a61b243158007164a2be406e845108a6150428f8b0681bb185431b91fb0cce3fb42cf80dc81ff03ec17d820e81f70424074cf13282a07042989233176603ec074950921b240bc773852f03be53bc2a08093023503eea0a9233176607042988205205e03fc30385071122080407d86190d0e190c9148ee6840b077ca77851b0126033e08e85408103197c067402f805e0202100d3670101023632f808c8053197c01440ad815a0202019c033010101ee32f807a80ef197c03b41fb8cbe54b200ec01d010100d601a8080811f023c04041f78cbe0fa20f8d073010107a668c808083cb197c90b406780ce02020e9d4ab0101072632f9070838f531c04041b785b202020d6c65f23dd066632f8d96832f197c79541958cbe4ba20c9c32f010106462658080831354fc0404179a92a02020bad053010105ae32f925482d3197c900415d8cbe42720adc65f0bad024e32f809282b316ec04041558b7202020a7c77b0101052e3278080826f193404041338c920202097c625010104ae32f865c824319ec040411d88e2020208dc4670101045e2378080822711dc04041118d020202084c2111e25030e36580c28197042403ec1a700fa05c40ef803102220c2c12d808f0672015c0568ecf1d62032c70a8c59029e3da2084c01d00fb0ce4040810904ce069c252803115064fc44688a8d150e230403e4109819e2a62083c2e7025503fe01881c08177184c05d40f380623bd2077c0312229039e01890c081c7002469440d587fa041a047c625011d033636081f0819300c40c240798e52039a01ac079006902be01888168117185c30840438e52010a040cad9011602045a2409f8a3e43a2040c081143e027c02e86e1019a05ac057803115262ce4a4c8645235e234458d88c1100e447406440af815e18f4066816b0062357c58d8807019102be50f809f00ba147c396848129de024c3768ac305be133c549409f95da027c56c80cd02d633ac48684fb0191027e0458b4481030204586408b8422287a040ca1f0102035429094ef02d602bc018809f01162dfa06ac21301030204004809f968a05ac06690d9094a2bfa040c009019a05ac0408a3f14fe436452680ab14ea00c4562954a8103027c04980cd2a7202bc28d80cd0c8614241ea88d5108e077c2a08451010102be066816b21b2190c28483d501aa234446080ae81ab54e406640af95fe02ac0b580d5015e2ed206ac0cd02d6445c46890d525b60584a038335223a2cc204fc0091689022e07188bf10c2231420a80cd09ba05ac5e1809f08fe444c06a854b0d8a022a071c0cd02d6447403e80d5971e02ac5eb408b81162da2066ca1f24662c9a064caff01562cc204fcb9528262eaa040cd79084501cea7181c902f90146053808080931834a62403f80120332017c6c1005e00c40048a730daa00fc50a86432342187430c8a4905e229aa01fc64d007e18742488a48807f00bc0048a730d8200c439b88bf202a00fc52f91af00a100fe017800914e600c43608737117e40544658825118a21bc2ad8048805f05fc03981430192027c50a9033005e00fc539861d0d8200c439b88cb104a22fc80a88c510de156c52f804991ee0124516409f819201cc0a1817f013e0354017ca3b005e28b206ac1430062033619c800c813f18740668643013e3c742738266813f190c30e809f0c861b5430e86c12a9228e2066c2c101de033204fc50b013d03262318a151aa601cc1f580d514e6190c0a180c90142150c0c980e180620032064c073028618740bf8503013f00c4826407380e62924a9f84711926027c96b895904920f2c1b7409f88e20e42039ca1308e2188c058947880bf01fc04e805f01220274512405f882a04dc04f807308a6017a039c0c9142a027409b809f08a601ca064c5170212262a039c073142a145c4c580c90a82038480040c988c20422039c481187a032420a80e30d9646540798581097e120461e815b0d961bb41848073048e08f412184490be6180c99895530c1103ce2408c3d0dda372485c40e38dda1b2c38b8597232a0ddc20a807f01c61c7485c84a5206d038e0e381431b0a2894048915b14350386651853b019345fc4c5405f82fe18e407f950311aa21c402f813722b65104099405f82fe03fca8188d510e2211c420863907a2272c2598cef02661b4416586050c563fb2020c143142a18e402f8a250082038450b950d11aa234443888c1019205fc0718615209a0cd4438887b14361684654940323f622bc1bb81fd08a20b1420440e38c2a1b448b290510c520e1c97185350b2e16d41b794d28193) (ReplayFast.packedGroup 6 0x476c2b1886d113e0124394840f119e538a024cac320ed011e05887510bee2b0c0514039806e005400d83350022006436580ab016218c4023908904de00e43a88411232a339a01cc1fd0d960ddc8ed81a70092014c2cb9417020617fc561803880a7184c2b188772831012692b8d8d0b7d011e36580b1008d00de00886cb016200dc023ce910d5643bc60a837f005e11ca01bc0b10156011c00891e3094a004400d8015006e02c4055804703fa0cd400c86cb0e2e069404a92290932066c1bb816123b605f409d94e300ea0612023c245032e065402f8165079a102a01bc483207a05dc9ab8898802b129400880b10c621ab437486eb006e0b1402392dd207a46b41ed848f237a00540bb817b20ea0d349e4828b194a04aa023c037058a004437586e90dda1ab4354801b0d961bd405580b10c6248a4938800324623db41d79573024a048c0c68e97070611cc14590891b2239b4734805f0e3238cc02383d904060122023d229058a02c41f5804b053203442a0805923a214d445e90a3039637446e2403780221ab400d86cb2ae6004400d86eb0dd21abc35480b10c6248a49388f6d075e0494091838308e600dc35582eb0256011c932837c806f3db4938812308e60ebc1c186ed1d2e063409286cb0dd648a491886e90d521bd405580b10c6242241398d911cda39a401b824507b2080c38c804986fa499429b812b056e024201bc00307d6012c5cd829901a238cc02c88bd2146372a00dc4a50022006436580ab016218c402482c51eda006c35686ed0dd649c41d7812502460e0c175917108e60574147922d0e32090401192290f220dbc0ee8115002603ba00dc0110d96012405580b1003617fc5db90ed24da0904076838301f2124c02581e30345006e318801b090640f48d6848f006d006e00886cb094a0124162801b003202c40298ae702762cb419b80af0d2a232c0b088250b4e067a029c4a500221b2c00c801b00920b1491481bb015602c431880530d8a018c5798ae307aa142401880af000e224445f94070d262184a99406380321b1491484a50022006c3658049058a184c055806303de2c4c31c85830d3203cc54c8007049a1144a4681df280e4224087854080c71a540b09407000d014e30994e303e6061428483d5209202ec46a813910e222ec332824d0b2e0a3c844858c809302c4888806304b20974017c123089d006e36580ab01621ba400d802f050e300412187168037006c7b686e90e52129436580b10c6203d4046804903423ee491c81a9035653b2024c0b101ea1ca40558631024a048c239828f048203b4025849308da102a00dcf6d0dd21ca425286cb015602c4318819f0216018c239828f245a03b401188990422060a00cc0ab025a006400d8b232a26038200dc0110d9602ac00c8b230906006c81e4019815648a45848011025a00c430a8939094a2ba449b86cb016218c42c183d5000e2a3c0ef821104ae2cdc5628f0700ea1424410889b02c20c64681910901321a240928123007e104c162908d0516080c14c831724da150402481cb05750046055817f003204b403f8b370022014c0034019894a01dc00c817f0126003466881ee80ef184c0bf85a10156033405883350186461c2b0837703fa102c7488451058a176c44f889d10de230403b40c3866a184c2d0886d10f6231445c80778e6e416c0a240198c2605fc2d080ab019a02c431880c303fa42242b0886d113e006422891a9081650ac83c816b058a50eca0e9457161500660bf85a10c2607f42b0886d113e422467d80190bb618cc31d82c500ee524ca1d8a90818716840588287291e159416280c6817f42240fd40b9a9c60b2c31b89f5137102460e8800680bf09145cd40558dd21c6a020c51b0a8100fe31b93db06c20d7405f9142805f18c40588f49221d001e02081430062001c01f8a24800f001c02a817f00820b040a1802f017202445098a1509f6046c02a817f0daa001c09781430a6200c49d4805f13fa052c50788b102e902e6252804080bf01540bf86d5028614c401886452342186430e8a1b0156284a02ac01d000f01040408a25141e015407886370082050c30a803127e223448d088c10d8a1edc50d80070185015607886cb0172010439681430c2a00c434486d30dbe1b8436e955b00aa231c438941914562b0c17389ff145e19548d7836500be285205cc0b90b2e01040a180311a06107c3628a1b20a2030e50984fb0582286205cc50301e2010404080c301720bb2078c1430062024c00683390083010450840e38d96024a03fc03122c10106071831500fe050c0208a0f023e2864a7e8a1681c701fc0a18041141e178c411803101fe0d7c0eb80e280ff050c0208a0f006254bc51240418082050c3628a0f143214c450d807f144a06445d1820f0012478c00381f680ff050c48684fb000e284a020c1430d8a1a3c344803101e228949ed8aa70a62286c4fe862b04ae489403f8041003903c60a187410a61037630b86e11e8a234c2ad88d510e218dc1ac81410cce450c1df845712aa4e0205cd0330081004e06e81df01fe03ec17d803101722b7c5908af329fa1b1459b86c916421b2c00385c7160a004c27d822123f2058446388bf1082218488985030a8207fc2288e970fee517205cc03101f6037431b80b915a21b7c4039497159a1b140038ad48173))) (q (q (ReplayFast.packedGroup 6 0x556c00088bf202a004ca9c8031000a556c45f901500264fc49198ad280270004002923304222cb40188009001e13eca85808716420ddca7780e3232900160008005042200c435f80370c2a13ec86c873b118e22fc420886117b63d941bb91951641001636286bf000208449198b2d0a622c8c0028ae702e20ce425293f500524a34016817301a6125a002c6c5164614c434786890d7e18e401886151726402c9608f450bde20ec44d80090c562354007884708a63fb43028427084a140c285838b18a22c52000d23300022c1c0ef92330422000459686150a3e004c00286891e8a23544388a8d28d6521a002c0312ab622fc80a93f1153e526400286df235e2ac2009c04300ba48cc1088b2d0c6e00c430a90bf15a64fc437088d511b221c4412893112662b9c805803f002609341628ba900c90016018861527ca039c5b14001800200140208341008e147c01a4047806208441a0800f0a3e01740ef8b210442058434d8e97006208840b0861509f61cec46388410336026ca35945c808300141088b12800b001431b80010062185402083410a3e003c27d88070e7622fc80a93f1008e058440d8035169d011e1f1851f018a18dc0ef821100621a6c8b0817f00863a5c84986cb17c2139422740438a3e0d0401a404195c62b3c48684fb006f00240074005a7ea00060ef80310002032c31d82cb000a00dc228804102e2077c2528339001e067427d880708ae3a5c7708eb91a563a02002c001019608440ef80050a82147c5894005859618ec0188b1308a2118473184fb001d0006002800104222a62000c00500860b2c31d80310c2a093c16380830ffa208c44e862d053e0a741b086670cca03640a683bf03b24e043eb80010f59010e1088af2800b002400240378c6e1854a4380a901e5001631b81df0062185400784fb100e1cec46388cb108242544388825000a00dc1588e6306ba0d8422883bf08ae18b40a6804127020a7c48a4037801e13ec01886150e7622fc01b82cb15360b2c27d80310c2a1cec45f9015006e18dc4038a9d235e461201ac1df29de02842a08093024a00d201ecc9d1b923142015c01929c5003e00c8b05000e00ac007817127ea1d1c19c800d28ea053c3578070801f00840218135007a34fc00740438056001c281800d03be4fd43a3833928ea015c57c86a7020e141c57b88cd18a100f60158747000e077c19c80df00a200f2007c00f026900ae015802115f100ae5708acd04a205fc01585030a0e142457b8af5000e262c0ef8541026200d623481f880572b8456686e1026a2794128817f0e8e1334469855b006a2bdc190800702c2077c021851f00561a6c00992ae80872b34570803513ca2bd41ea81f5026a09440bf801d0c2a2bd43218af7124e54bc0848d3e806b2b84566813504a205fc36586ed2392465409280312a5e34fc00385c90702146c8c7804d18a21b2401a403b8a36001a01cc1cf012202f41a54037a02a50142be8a84806b0e941e387168057053c08d851f03c2064a013c01d0019008e09f838f02710086919800680370f340ad40198422001a00ac15902aa012a008c1df000d003e0188d02801b003444a8006801b0034298801102fe1b541608721094a0ce4018800f000e4fd40b8801701f60c2c00a94751d6219148ce82df2342234c455861d09c22be2006c01102fe1b540069499000e005e9fa807c801b051446980070022156c07d817f0daa0034160825b067202b409793f502e201f4a3a82df05e6083400b80a700ae074c91781db006a06da00bd3f528ea1a9c04784a506e607c40998138802b0c2c07d8f6a8023538c19c801105822cb427d80fb061600c47b5400d802e05fc0068014802f0ce404980e0802b001c04094e3067205c407d928d198e3334036812c801b005404083390d1e1b044a681af29c618dc0a2800703be024c07d830b1dbe003406e880c802b005425280171c8e04d200bc5a10b2e129457d8ebf0da2005c25d9287021a12da00bc4a5026a0b9c00a8339158e00b200ac0810023129458240098162004400a802300120ddc205951508da00e2004c00900460b1400d83350032184c00b85971b0a538c4579143113e1a24436855e802f0044011802105a6006c13980150d9618c438b8711002e14f414c85372a2a04940ab80d521560a9c84f81d5000d005e011800900360054008802105a60b5436592290e2e016c1398335094a006405886312352102ca6883cf0706463c175806f17be328c2278db50336127409e854103ce30bc0b080590a06030400b8dad1e1e009c0be94e310d204ea010c0210012008c162801b066a129400c80b10c62165c21691a9079e50ac557802a8043004401180150d96072438b40098036008c13582c5002a0cd4252801100321b2c058863100f20024080816900720ddc04e80210c2600dc332889f113a226c812902b11821fec88e817d034e061409f80530d6a4464a9a8ce48073102c24c80f9012e10645ac40378b2e166438b820902720bec077402b8c26152c6c2866502fa069c044889a804f476c6c282311715002600d802304d601e4008801505a6002432c87430d9618c402a8043231e0c240f1804e804700dc00a801b066a00643098011015602c4318803904ae085432a828b0076495c0fe90890056008c0138c2f0b1a03f42cb804706ee) (ReplayFast.packedGroup 5 0x45c78d400580020072001c0270003001c0008003000a004a001c001246604ec0018001000a0612001c00507aa002400140058002006c02e817d0002006c12b81b900ba077c28f90e7005600d40078617000a10fc2a08451028a000431b81b327e21b8446a88d310e2156c33382c5141a082c17c813f0276049c0598bae8037001428f81df0a821144873800f0c2e008ca43889b003e4054a4c869101121b7c000803500360602011c001034d007e000802a8037003c30b851f03be06cc00083e3006a51d435781070a82018422880b8800b10fc000809f001e0f4c09d4003804a001404986cb000612048ca91c90b0200f2001c025000a024c37a800303be48cc0078001003600ac3658025246200041088029005a04a437a861703e606fc3a488d511a62364423874f104a00bc00f82cf059a00dc0118422806f06c40c3814708fe15cc77e80c9096a428a017c00108a60612016c61703e600b40df874911aa234c46888d9102621c43a790d5104a198c34b88af08aa115c0d88167030e051c166854d0af6216404592db08fe4fd41c6808503d6063c0648163096a230a016c14902a60544229925e8037000410892330052003c30b802508a2006c2cb9039005500a60da814902a61414596401b80f60794002853701261b2c00d83c9075e0c2438b401b80f607940d693bb017a1b2c0ef83090e2e3974938818d228100160ef8211004a00040f9800529de15242a1845103ca01ec28180290626006c01683c9038200dc76f402d801e185c000802b097606fc3a481c5252900a6007861700020c2401592450e3100960168029004a02dc01c80b703be19542a4854308da00bc34f86a10d4a1a9c36586d1017e50cc12b955300d60bac091816d023100be32a91c3005e4ddc12f8c2f0d5249941d740398caa024c36586eb1eda028c10b802f805e104a012c1df005a00a432a8211007e024c36586eb042a3a3c020922b01ee164c6178043256e0094242844f024a3a5c22380bd0072150402381cd210e4742023c00f03be05c40c6818b038627747748d7707e2308a01cce9703be48cc0008537155a4fd401c802b13ba06340da8dcf19e1010e2de86cb03be1264a8a84971d2e111c03480bd02de02940e681cf0a6e0ad2020c6cb2336233424c849725c2463c94d403f807e1bac06d81f70e3500fe0148211000a07b40f2807b062603a40ef8edf006e0f141e683c9075e467a01bc1ad2776066405e92e70c0a3752016c0290de612040ef821929de146c2a084c50262024c3658215232a38d414c80d680530004009c1a7000b00040158185028a4fc446a88712a4200da000c031000a)) (q (ReplayFast.packedGroup 4 0x614451813903d2005200bc0010006001c01781c68007001400d817f0006005a00dc003000214c401880070036003c08e8201016203ac20581fd06ee476c574952f15a9006e2988021005a00040bf8031025e14c4003801b026e046c08880fb0b2e00a200dd0d900622b8ca978ace801300040588066800f002400340178036009c0124009800200640044007800200640db8001001e00140bf82c5022600d401780312032232c412800703ae03ec1b14007806200140bf9019117e413c80a861d0072140c00e921f295e21f400380171595007628180050a6200ec010801f227a008a00cc1e3000a0c2c0019515024a0ddc0af8021003a001485580190a6200c40bf80fb061600b401e800f203200cc4638503108222b42a0403d800204bc0589109019e14dc93681bd07c100ce80c88c71082451c27d876907ea3e4c05a8e56805b007c57389ef15a500760008005003200c40bf854300660624281800f0042007427d88d1005900e600085410242150a01bd4ef000d00d60088548801302c400481b6806703ec072402f8002053c0018018805b47fc00f40298d82426480c401d9182000430e801d0635006600c8072804f0064082402580322b7a011c0191641007e00c8b2c80370064579400d800200640068033069d004e0ef81788013) (ReplayFast.packedGroup 2 0x38003005e0024001802f000200dc09f400180020084001813b001e0f4c003802f001600ac0028633029604dc0999117034e061409c88d5108e0112002c001000600bc0028011000e006400b92a5183a0054009800c802b00040028021000604ec015850702fe1b540178019002e1d3446a88130b2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28960 : (runProg 6 (evenMask 217) (s28960,get4 s28960 0) p28960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h31 h32 h64 h78 h86 h90 h91 h96 h106 h108 h112
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28960 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3543,(R Z7841 u64 64),(R u1 Z4 1)⟩,⟨(R Z888 u26 26),(R Z4925 u15 15),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1957,Z5962,Z1957,Z1957⟩,⟨(R u117 Z2744 117),(R Z6937 u31 31),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3787,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1120 86),(R Z5056 u15 15),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6174,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2908,(R Z7253 u110 110),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z392 1),(R Z4116 u15 15),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1401 32),(R (R Z5360 u26 26) u90 90),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6361,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R Z3077 u64 64),(R Z7481 u108 108),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z644,Z4408,Z644,Z644⟩,⟨(R u106 Z1746 106),Z5584,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2646,Z6617,Z2646,Z2646⟩,⟨Z3319,Z7712,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R (R (R Z4949 u15 15) u26 26) u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1995,(R Z5994 u31 31),Z1995,Z1995⟩,⟨(R u117 Z2781 117),(R Z6991 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3829,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R Z1155 u31 31),(R Z5216 u91 91),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6226,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u121 Z2931 121),(R (R Z7289 u64 64) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4252,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1473 u31 31),(R (R Z5389 u26 26) u90 90),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u112 Z2437 112),(R Z6416 u31 31),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7615,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4509,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1808,Z5730,Z1808,Z1808⟩,⟨Z2677,(R (R Z6686 u64 64) u108 108),Z2677,Z2677⟩,⟨Z3372,Z7730,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3675,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4976 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2021,Z6046,Z2021,Z2021⟩,⟨(R u53 Z2819 53),(R Z7031 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z322,Z3874,Z322,Z322⟩,⟨Z1180,Z5299,Z1180,Z1180⟩,⟨Z2234,(R Z6274 u108 108),Z2234,Z2234⟩,⟨(R u57 Z2947 57),(R Z7396 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4297 u26 26) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1593,(R (R Z5412 u26 26) u90 90),Z1593,Z1593⟩,⟨(R u112 (R (R Z2502 u108 108) u110 110) 112),(R Z6492 u64 64),(R u112 (R (R Z2502 u108 108) u110 110) 112),(R u112 (R (R Z2502 u108 108) u110 110) 112)⟩,⟨(R Z3207 u110 110),(R (R Z7655 u31 31) u108 108),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z746,Z4604,Z746,Z746⟩,⟨(R u4 Z1838 4),Z5812,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2703,Z6786,Z2703,Z2703⟩,⟨Z3418,(R Z7767 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3733,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1064 117),(R Z5023 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u112 Z2058 112),Z6109,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2878,Z7160,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z351 4),Z3938,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),(R (R Z5328 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2302,Z6317,Z2302,Z2302⟩,⟨(R u57 Z3012 57),(R Z7449 u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z599,(R Z4324 u91 91),Z599,Z599⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z5479 u91 91),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2582,Z6537,Z2582,Z2582⟩,⟨Z3258,(R Z7686 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u112 Z791 112),Z4684,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u117 Z1911 117),Z5866,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2724 53),Z6867,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3475,Z7821,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3559,(R Z7852 u64 64),(R u1 Z8 1)⟩,⟨(R Z914 u90 90),(R Z4932 u15 15),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1971 u110 110),Z5970,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2749 117),(R Z6970 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3794,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1124 86),(R (R Z5197 u26 26) u90 90),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u121 Z2121 121),Z6185,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2914 57),(R (R Z7264 u31 31) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4196 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R Z5367 u26 26) u90 90),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2415,Z6373,Z2415,Z2415⟩,⟨Z3089,(R Z7511 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u78 Z681 78),Z4472,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1761,Z5696,Z1761,Z1761⟩,⟨Z2658,(R Z6634 u108 108),Z2658,Z2658⟩,⟨Z3331,(R Z7717 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R (R Z4954 u15 15) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2003,(R Z6009 u108 108),Z2003,Z2003⟩,⟨(R u117 Z2785 117),Z7016,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3835,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1160,Z5234,Z1160,Z1160⟩,⟨Z2194,Z6234,Z2194,Z2194⟩,⟨(R u121 Z2935 121),(R Z7323 u31 31),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4268 u26 26) u90 90),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1487,(R (R Z5394 u26 26) u90 90),Z1487,Z1487⟩,⟨Z2442,(R Z6446 u64 64),Z2442,Z2442⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7625 u108 108),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z734,Z4532,Z734,Z734⟩,⟨Z1816,Z5748,Z1816,Z1816⟩,⟨Z2684,(R Z6708 u64 64),Z2684,Z2684⟩,⟨Z3378,(R (R Z7736 u31 31) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3689,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4994 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2026,Z6058,Z2026,Z2026⟩,⟨(R u117 Z2833 117),Z7038,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z329,Z3878,Z329,Z329⟩,⟨(R u32 Z1190 32),Z5311,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2238 u108 108),(R Z6292 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 Z2974 121),(R Z7429 u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4303 u26 26) u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5416 u26 26) u90 90),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u112 (R (R Z2506 u108 108) u110 110) 112),Z6501,(R u112 (R (R Z2506 u108 108) u110 110) 112),(R u112 (R (R Z2506 u108 108) u110 110) 112)⟩,⟨(R Z3232 u64 64),(R (R Z7659 u31 31) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z750,Z4616,Z750,Z750⟩,⟨(R u68 Z1857 68),Z5827,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2707,Z6819,Z2707,Z2707⟩,⟨Z3425,(R (R Z7781 u31 31) u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3741,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1103 86),(R Z5028 u15 15),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u112 Z2065 112),Z6121,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2884 u64 64),(R Z7197 u108 108),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4060 u15 15) u26 26) u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),(R (R Z5334 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2319,(R Z6329 u108 108),Z2319,Z2319⟩,⟨(R u121 Z3026 121),(R Z7455 u31 31),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4340 u91 91),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u65 Z1689 65),(R Z5505 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2601,Z6557,Z2601,Z2601⟩,⟨Z3263,(R Z7692 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z814 1),Z4696,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,Z5874,Z1919,Z1919⟩,⟨(R u53 Z2729 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3493,(R Z7825 u108 108),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R (R (R Z4938 u15 15) u26 26) u90 90),Z940,Z940⟩,⟨(R Z1975 u110 110),Z5978,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2753,Z6980,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z213 65),Z3800,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1128 86),(R (R Z5203 u26 26) u90 90),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u121 Z2128 121),Z6194,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),Z7275,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4209,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5371 u26 26) u90 90),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u112 Z2429 112),(R Z6382 u108 108),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R Z3099 u108 108),Z7567,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u78 Z689 78),Z4489,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1787,Z5719,Z1787,Z1787⟩,⟨Z2662,(R Z6650 u64 64),Z2662,Z2662⟩,⟨Z3339,(R Z7722 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3641,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4962 u15 15) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2008,(R Z6028 u64 64),Z2008,Z2008⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7020,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3858,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1164,Z5277,Z1164,Z1164⟩,⟨Z2207,Z6245,Z2207,Z2207⟩,⟨(R u121 Z2939 121),Z7343,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z526,(R (R Z4281 u26 26) u90 90),Z526,Z526⟩,⟨Z1498,(R (R Z5404 u26 26) u90 90),Z1498,Z1498⟩,⟨Z2446,Z6453,Z2446,Z2446⟩,⟨Z3177,(R Z7639 u110 110),Z3177,Z3177⟩⟩,⟨⟨Z738,Z4540,Z738,Z738⟩,⟨(R u4 Z1825 4),Z5794,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2693,Z6725,Z2693,Z2693⟩,⟨Z3385,(R Z7749 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3696,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1041 53),(R Z5001 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2030,Z6074,Z2030,Z2030⟩,⟨(R u117 Z2843 117),(R Z7117 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z334,Z3882,Z334,Z334⟩,⟨(R Z1205 u22 22),(R (R (R Z5318 u26 26) u90 90) u91 91),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2263 u42 42) u48 48),Z6298,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7435 u31 31),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4307 u26 26) u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5425 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6514 u108 108),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3237 u31 31),Z7671,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z754,Z4633,Z754,Z754⟩,⟨(R u53 Z1874 53),Z5855,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2714,(R Z6830 u31 31),Z2714,Z2714⟩,⟨Z3443,(R (R (R Z7793 u31 31) u64 64) u110 110),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3756,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1110 86),(R Z5034 u15 15),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u112 Z2070 112),Z6141,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2893,(R Z7237 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z372 68),(R Z4076 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1355,(R (R Z5338 u26 26) u90 90),Z1355,Z1355⟩,⟨(R Z2342 u110 110),Z6340,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 Z3037 121),Z7461,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4360 u91 91),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u65 Z1700 65),Z5551,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,(R Z6573 u31 31),Z2610,Z2610⟩,⟨(R u112 Z3296 112),(R Z7696 u64 64),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u65 Z843 65),Z4708,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1939,Z5910,Z1939,Z1939⟩,⟨(R u53 Z2736 53),Z6910,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3500,Z7830,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u91 91),(R (R (R Z4944 u15 15) u26 26) u90 90),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1982,Z5986,Z1982,Z1982⟩,⟨(R u53 Z2758 53),Z6985,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z225,Z3823,Z225,Z225⟩,⟨Z1141,(R (R Z5207 u26 26) u90 90),Z1141,Z1141⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6210,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u57 Z2927 57),(R (R Z7283 u108 108) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z436,Z4224,Z436,Z436⟩,⟨Z1464,(R (R Z5385 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u112 Z2433 112),Z6406,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R Z3103 u108 108),(R Z7596 u64 64),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u78 Z699 78),Z4499,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1794,Z5723,Z1794,Z1794⟩,⟨Z2667,(R Z6672 u64 64),Z2667,Z2667⟩,⟨Z3353,(R (R Z7726 u64 64) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3651,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R Z4970 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2012,Z6037,Z2012,Z2012⟩,⟨(R u53 Z2809 53),(R Z7026 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z304,Z3862,Z304,Z304⟩,⟨Z1176,Z5283,Z1176,Z1176⟩,⟨Z2226,Z6254,Z2226,Z2226⟩,⟨(R u121 Z2943 121),(R Z7358 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4291 u26 26) u90 90),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z5408 u26 26) u90 90),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u112 Z2489 112),(R Z6473 u108 108),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R Z3181 u64 64),Z7649,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z742,Z4549,Z742,Z742⟩,⟨(R u4 Z1833 4),Z5808,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2698,Z6749,Z2698,Z2698⟩,⟨Z3412,(R Z7760 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3727,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5008 u15 15),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2052 u48 48),(R Z6098 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2847 117),Z7126,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3886,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u86 Z1221 86),(R (R (R Z5323 u26 26) u90 90) u91 91),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2267 u48 48),Z6306,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3002 57),(R Z7440 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4311 u26 26) u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1620 32),(R Z5473 u91 91),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6529 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3246,(R (R Z7681 u64 64) u108 108),Z3246,Z3246⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4644,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u117 Z1903 117),Z5860,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2718,(R Z6847 u64 64),Z2718,Z2718⟩,⟨Z3470,(R (R Z7814 u64 64) u110 110),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3778,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1116 86),(R Z5047 u15 15),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u112 Z2076 112),(R Z6165 u64 64),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2904,Z7246,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z379 68),(R Z4092 u15 15),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1367 u31 31),(R (R Z5355 u26 26) u90 90),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2347,(R Z6348 u64 64),Z2347,Z2347⟩,⟨Z3072,(R Z7469 u108 108),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z633 78),Z4380,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1734 u42 42),Z5562,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,(R Z6594 u31 31),Z2634,Z2634⟩,⟨(R u112 Z3304 112),(R (R Z7701 u31 31) u110 110),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u65 Z854 65),Z4728,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1948,Z5954,Z1948,Z1948⟩,⟨(R u117 Z2740 117),(R Z6916 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3522,(R Z7835 u108 108),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R (R Z7843 u108 108) u110 110),(R u1 Z5 1)⟩,⟨(R u86 Z891 86),(R Z4926 u15 15),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1962,Z5965,Z1962,Z1962⟩,⟨(R u117 Z2745 117),Z6939,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3789,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1121 86),(R (R (R Z5193 u26 26) u90 90) u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6177,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2909,Z7254,Z2909,Z2909⟩⟩,⟨⟨(R u1 Z398 1),(R Z4118 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1403,(R (R Z5361 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2401,Z6362,Z2401,Z2401⟩,⟨Z3083,(R Z7483 u110 110),Z3083,Z3083⟩⟩,⟨⟨Z651,Z4412,Z651,Z651⟩,⟨(R u106 Z1749 106),Z5682,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2648,Z6621,Z2648,Z2648⟩,⟨Z3321,(R Z7713 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R (R (R Z4950 u15 15) u26 26) u90 90),Z970,Z970⟩,⟨Z1998,(R Z5996 u31 31),Z1998,Z1998⟩,⟨(R u117 Z2782 117),(R Z7000 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3830,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1156,(R Z5217 u91 91),Z1156,Z1156⟩,⟨Z2189,(R Z6230 u64 64),Z2189,Z2189⟩,⟨(R u121 Z2932 121),Z7290,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R (R Z4256 u26 26) u90 90) u91 91),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1476,(R (R Z5391 u26 26) u90 90),Z1476,Z1476⟩,⟨Z2438,Z6417,Z2438,Z2438⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7616,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4512,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1813,Z5741,Z1813,Z1813⟩,⟨Z2679,(R (R Z6688 u64 64) u108 108),Z2679,Z2679⟩,⟨Z3373,(R Z7731 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3677,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4977 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2022,Z6049,Z2022,Z2022⟩,⟨(R u53 Z2820 53),Z7034,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z323,Z3875,Z323,Z323⟩,⟨Z1181,Z5300,Z1181,Z1181⟩,⟨Z2235,(R Z6277 u110 110),Z2235,Z2235⟩,⟨(R u57 Z2948 57),Z7416,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4300 u26 26) u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1594,(R (R Z5413 u26 26) u90 90),Z1594,Z1594⟩,⟨(R u112 (R (R Z2503 u108 108) u110 110) 112),Z6493,(R u112 (R (R Z2503 u108 108) u110 110) 112),(R u112 (R (R Z2503 u108 108) u110 110) 112)⟩,⟨(R Z3208 u110 110),(R (R Z7656 u31 31) u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z747,Z4605,Z747,Z747⟩,⟨(R u68 Z1848 68),Z5813,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2704,Z6787,Z2704,Z2704⟩,⟨Z3420,(R Z7768 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3735,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),(R Z5024 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2059,Z6110,Z2059,Z2059⟩,⟨(R Z2880 u64 64),Z7189,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),Z3958,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1250 57),(R (R Z5329 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2304,Z6321,Z2304,Z2304⟩,⟨(R u57 Z3013 57),Z7450,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z618,(R Z4325 u91 91),Z618,Z618⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5483 u91 91),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2583,Z6541,Z2583,Z2583⟩,⟨Z3259,(R Z7687 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4688,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u117 Z1913 117),Z5867,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2725 53),(R Z6868 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3488,(R Z7822 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3574,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R Z4933 u15 15),Z917,Z917⟩,⟨(R Z1972 u110 110),Z5973,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2750 117),Z6971,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3795,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u86 Z1125 86),(R (R Z5199 u26 26) u90 90),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u121 Z2123 121),Z6189,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2916 57),Z7272,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4200,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R Z5368 u26 26) u90 90),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨Z2418,Z6374,Z2418,Z2418⟩,⟨Z3091,(R Z7530 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u78 Z683 78),Z4477,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1765,Z5697,Z1765,Z1765⟩,⟨Z2659,Z6641,Z2659,Z2659⟩,⟨Z3333,(R Z7718 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R (R Z4957 u15 15) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2004,(R Z6010 u108 108),Z2004,Z2004⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7017 u108 108),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u86 Z264 86),Z3837,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1161,Z5254,Z1161,Z1161⟩,⟨Z2196,Z6237,Z2196,Z2196⟩,⟨(R u121 Z2936 121),Z7332,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4272 u26 26) u90 90),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1495,(R (R Z5395 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2443,(R Z6448 u64 64),Z2443,Z2443⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7627 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z735,Z4536,Z735,Z735⟩,⟨Z1817,Z5749,Z1817,Z1817⟩,⟨Z2689,(R Z6710 u64 64),Z2689,Z2689⟩,⟨Z3380,(R Z7739 u31 31),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3690,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4997 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2027,Z6061,Z2027,Z2027⟩,⟨(R u117 Z2834 117),(R Z7048 u108 108),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z330,Z3879,Z330,Z330⟩,⟨(R u32 Z1191 32),(R (R (R Z5313 u26 26) u90 90) u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2239 u108 108),Z6293,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7431,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4304 u26 26) u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5417 u26 26) u90 90),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6505,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7660,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z751,Z4617,Z751,Z751⟩,⟨(R u68 Z1860 68),Z5830,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2709,(R Z6824 u108 108),Z2709,Z2709⟩,⟨Z3427,(R (R Z7786 u31 31) u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3743,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1104 86),(R Z5030 u15 15),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2066,Z6125,Z2066,Z2066⟩,⟨(R Z2885 u64 64),Z7200,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4064 u15 15) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5335 u26 26) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2320,(R Z6330 u108 108),Z2320,Z2320⟩,⟨(R u121 Z3027 121),(R (R Z7456 u31 31) u108 108),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4345 u91 91),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u65 Z1692 65),Z5534,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z6561,Z2602,Z2602⟩,⟨Z3291,(R Z7693 u110 110),Z3291,Z3291⟩⟩,⟨⟨(R u1 Z823 1),Z4700,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,Z5882,Z1924,Z1924⟩,⟨(R u53 Z2731 53),Z6898,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3495,(R (R Z7826 u64 64) u108 108),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R (R Z4940 u15 15) u26 26) u90 90),Z941,Z941⟩,⟨(R Z1976 u110 110),Z5981,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2754 53),(R Z6981 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3801,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1129,(R (R Z5204 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u106 Z2171 106),(R Z6198 u31 31),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2921 57),Z7276,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4212,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5372 u26 26) u90 90),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u112 Z2430 112),(R Z6385 u110 110),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3100,Z7576,Z3100,Z3100⟩⟩,⟨⟨(R u78 Z690 78),Z4492,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1788,Z5720,Z1788,Z1788⟩,⟨Z2663,(R Z6652 u64 64),Z2663,Z2663⟩,⟨Z3341,(R (R Z7723 u108 108) u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3642,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4964 u15 15) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2009,Z6029,Z2009,Z2009⟩,⟨Z2806,(R Z7021 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z281,Z3859,Z281,Z281⟩,⟨Z1165,Z5280,Z1165,Z1165⟩,⟨Z2210,Z6249,Z2210,Z2210⟩,⟨(R u121 Z2940 121),(R Z7344 u31 31),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4283 u26 26) u90 90),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1499,(R (R Z5405 u26 26) u90 90),Z1499,Z1499⟩,⟨Z2447,Z6454,Z2447,Z2447⟩,⟨Z3178,Z7640,Z3178,Z3178⟩⟩,⟨⟨Z739,Z4544,Z739,Z739⟩,⟨(R u4 Z1827 4),Z5795,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2694,(R Z6730 u64 64),Z2694,Z2694⟩,⟨Z3386,Z7751,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3719,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1043 53),(R Z5003 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2033,Z6078,Z2033,Z2033⟩,⟨(R u117 Z2844 117),(R Z7119 u31 31),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3883,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u86 Z1209 86),(R (R (R Z5319 u26 26) u90 90) u91 91),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6301,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z2999,Z7437,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4308 u26 26) u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1605 u91 91),(R Z5428 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6521,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3243,(R Z7672 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z755,Z4635,Z755,Z755⟩,⟨(R u53 Z1879 53),Z5856,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2715,Z6837,Z2715,Z2715⟩,⟨Z3445,(R (R Z7795 u31 31) u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3763,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1113 86),(R Z5035 u15 15),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u112 Z2071 112),(R Z6149 u108 108),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2898,Z7241,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z373 68),(R Z4080 u15 15),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1363 u31 31),(R (R Z5339 u26 26) u90 90),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2344 u110 110),Z6341,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z3039 121),Z7466,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4364 u91 91),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1703 65),Z5555,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,(R Z6574 u31 31),Z2611,Z2611⟩,⟨(R u112 Z3298 112),(R Z7698 u31 31),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u65 Z845 65),Z4716,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1942,Z5914,Z1942,Z1942⟩,⟨(R u117 Z2737 117),Z6911,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3501,(R Z7831 u64 64),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,(R (R (R Z4946 u15 15) u26 26) u90 90),Z966,Z966⟩,⟨Z1984,Z5989,Z1984,Z1984⟩,⟨(R u53 Z2759 53),Z6986,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z228,Z3826,Z228,Z228⟩,⟨(R Z1151 u31 31),(R Z5211 u91 91),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6213 u108 108),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u57 Z2928 57),(R Z7285 u108 108),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z440,Z4232,Z440,Z440⟩,⟨(R Z1469 u31 31),(R (R Z5386 u26 26) u90 90),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u112 Z2434 112),Z6409,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R Z3104 u108 108),(R (R Z7601 u31 31) u110 110),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4500,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1796,Z5726,Z1796,Z1796⟩,⟨Z2668,(R Z6678 u108 108),Z2668,Z2668⟩,⟨Z3355,(R Z7727 u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3671,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4971 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2013,Z6041,Z2013,Z2013⟩,⟨(R u53 Z2810 53),(R Z7028 u108 108),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3866,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1177,Z5288,Z1177,Z1177⟩,⟨Z2230,Z6261,Z2230,Z2230⟩,⟨(R u121 Z2944 121),(R Z7361 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4292 u26 26) u90 90),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u86 Z1535 86),(R (R Z5409 u26 26) u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u112 Z2490 112),(R Z6477 u110 110),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R Z3182 u64 64),(R Z7651 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z743,Z4552,Z743,Z743⟩,⟨(R u4 Z1834 4),Z5809,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2699,Z6781,Z2699,Z2699⟩,⟨Z3413,(R (R Z7762 u64 64) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3729,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5010 u15 15),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2053,(R Z6100 u64 64),Z2053,Z2053⟩,⟨(R u117 Z2848 117),(R Z7136 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3898 u15 15),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u86 Z1224 86),(R (R (R Z5324 u26 26) u90 90) u91 91),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6309,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 Z3003 57),Z7441,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4312 u26 26) u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1623 32),(R Z5476 u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2560,(R Z6530 u64 64),Z2560,Z2560⟩,⟨Z3247,(R Z7682 u110 110),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z785 78),Z4648,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u117 Z1905 117),Z5861,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2721 53),(R Z6862 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3471,(R Z7818 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3780,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1117 86),(R Z5049 u15 15),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2079,(R Z6168 u64 64),Z2079,Z2079⟩,⟨Z2905,(R Z7247 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z384,(R Z4104 u15 15),Z384,Z384⟩,⟨Z1394,(R (R Z5357 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2356,Z6350,Z2356,Z2356⟩,⟨(R Z3073 u64 64),Z7472,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4385,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1736 u42 42),Z5564,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2635,(R (R Z6600 u31 31) u64 64),Z2635,Z2635⟩,⟨(R u112 Z3307 112),(R Z7702 u31 31),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨Z859,Z4732,Z859,Z859⟩,⟨Z1949,Z5957,Z1949,Z1949⟩,⟨(R u117 Z2741 117),Z6917,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3536,(R Z7837 u110 110),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3548,(R (R (R Z7845 u64 64) u108 108) u110 110),(R u1 Z6 1)⟩,⟨(R u86 Z897 86),(R Z4928 u15 15),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1963,Z5966,Z1963,Z1963⟩,⟨(R u117 Z2747 117),Z6940,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3792,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u86 Z1122 86),(R (R Z5194 u26 26) u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6181,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2910,(R Z7256 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u1 Z405 1),(R Z4120 u15 15),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1404,(R (R Z5362 u26 26) u90 90),Z1404,Z1404⟩,⟨Z2412,(R Z6365 u31 31),Z2412,Z2412⟩,⟨Z3085,(R (R Z7485 u64 64) u110 110),Z3085,Z3085⟩⟩,⟨⟨(R u78 Z679 78),Z4420,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u106 Z1752 106),Z5693,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2649,(R Z6628 u64 64),Z2649,Z2649⟩,⟨Z3323,Z7715,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4951 u15 15) u26 26) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2000,Z5997,Z2000,Z2000⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7005 u31 31) u110 110),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3831,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1157,(R Z5218 u91 91),Z1157,Z1157⟩,⟨Z2191,(R Z6232 u64 64),Z2191,Z2191⟩,⟨(R u121 Z2933 121),Z7296,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z4260 u26 26) u90 90),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1481,(R (R Z5392 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2440,(R Z6430 u108 108),Z2440,Z2440⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7617 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z732,Z4520,Z732,Z732⟩,⟨Z1814,Z5745,Z1814,Z1814⟩,⟨Z2681,(R (R Z6700 u64 64) u110 110),Z2681,Z2681⟩,⟨Z3375,(R Z7732 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3683,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4978 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2024,Z6053,Z2024,Z2024⟩,⟨(R u53 Z2821 53),(R Z7035 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z327,Z3876,Z327,Z327⟩,⟨Z1182,Z5303,Z1182,Z1182⟩,⟨(R Z2236 u108 108),Z6285,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 Z2951 57),(R Z7418 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4301 u26 26) u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1595,(R (R Z5414 u26 26) u90 90),Z1595,Z1595⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6494,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨(R Z3209 u110 110),(R Z7657 u31 31),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z748,Z4608,Z748,Z748⟩,⟨(R u68 Z1851 68),Z5816,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2705,(R Z6788 u108 108),Z2705,Z2705⟩,⟨Z3422,(R (R Z7778 u31 31) u110 110),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3738,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R Z5025 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u112 Z2061 112),Z6113,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2881 u64 64),Z7190,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4056 u15 15),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1256 u26 26),(R (R Z5331 u26 26) u90 90),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2316,Z6322,Z2316,Z2316⟩,⟨(R u57 Z3014 57),(R Z7452 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4328 u91 91),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1659,(R Z5500 u91 91),Z1659,Z1659⟩,⟨Z2585,Z6545,Z2585,Z2585⟩,⟨Z3260,(R Z7688 u31 31),Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4689,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u117 Z1914 117),Z5868,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),(R Z6873 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3489,(R (R Z7823 u108 108) u110 110),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R Z4935 u15 15),Z935,Z935⟩,⟨Z1973,Z5974,Z1973,Z1973⟩,⟨(R u117 Z2751 117),Z6972,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3797,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1126 86),(R (R Z5200 u26 26) u90 90),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u121 Z2125 121),Z6190,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),(R Z7273 u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4205,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R Z5369 u26 26) u90 90),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R (R Z2424 u15 15) u48 48),Z6378,(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨Z3093,(R (R Z7538 u31 31) u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z684 78),Z4480,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1779,Z5698,Z1779,Z1779⟩,⟨Z2660,Z6642,Z2660,Z2660⟩,⟨Z3335,Z7720,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R (R Z4958 u15 15) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2005,Z6021,Z2005,Z2005⟩,⟨(R u117 Z2787 117),(R Z7018 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3839,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1162,Z5263,Z1162,Z1162⟩,⟨Z2198,Z6238,Z2198,Z2198⟩,⟨(R u121 Z2937 121),(R Z7334 u31 31),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4277 u26 26) u90 90),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1496,(R (R Z5396 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2444,Z6449,Z2444,Z2444⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7631 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z736,Z4537,Z736,Z736⟩,⟨Z1818,Z5752,Z1818,Z1818⟩,⟨Z2690,Z6716,Z2690,Z2690⟩,⟨Z3382,(R (R Z7740 u31 31) u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3691,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R Z4998 u15 15),Z1023,Z1023⟩,⟨Z2028,Z6062,Z2028,Z2028⟩,⟨(R u117 Z2835 117),Z7071,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z332,Z3880,Z332,Z332⟩,⟨(R u32 Z1200 32),(R (R (R Z5315 u26 26) u90 90) u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2240 u108 108),Z6294,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 Z2977 121),(R Z7433 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4305 u26 26) u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5420 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6506,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7665,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z752,Z4620,Z752,Z752⟩,⟨(R u68 Z1863 68),Z5834,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2710,(R Z6828 u64 64),Z2710,Z2710⟩,⟨Z3430,(R (R (R Z7790 u31 31) u64 64) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3749,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1105 86),(R Z5031 u15 15),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u112 Z2067 112),Z6129,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2891,Z7220,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z367 68),(R Z4068 u15 15),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1343,(R (R Z5336 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2321,(R Z6333 u110 110),Z2321,Z2321⟩,⟨(R u121 Z3028 121),(R (R Z7457 u31 31) u110 110),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4347 u91 91),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u65 Z1694 65),Z5538,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,(R Z6565 u64 64),Z2607,Z2607⟩,⟨(R u112 Z3293 112),Z7694,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u1 Z825 1),Z4704,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1935,Z5898,Z1935,Z1935⟩,⟨(R u53 Z2732 53),Z6902,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3496,(R Z7827 u110 110),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z950,(R (R (R Z4941 u15 15) u26 26) u90 90),Z950,Z950⟩,⟨Z1977,Z5982,Z1977,Z1977⟩,⟨(R u53 Z2755 53),Z6982,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3803,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1132,(R (R Z5205 u26 26) u90 90),Z1132,Z1132⟩,⟨(R u106 Z2182 106),Z6201,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2922 57),(R Z7277 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4219,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R (R Z5382 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u112 Z2431 112),Z6394,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R Z3101 u108 108),(R Z7577 u64 64),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u78 Z692 78),Z4496,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1789,Z5721,Z1789,Z1789⟩,⟨Z2665,(R Z6654 u108 108),Z2665,Z2665⟩,⟨Z3351,(R Z7724 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3644,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4965 u15 15) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2010,Z6033,Z2010,Z2010⟩,⟨(R u53 Z2807 53),(R Z7023 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3860,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1172,Z5281,Z1172,Z1172⟩,⟨Z2212,Z6250,Z2212,Z2212⟩,⟨(R u121 Z2941 121),(R Z7349 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z541,(R (R Z4284 u26 26) u90 90),Z541,Z541⟩,⟨Z1500,(R (R Z5406 u26 26) u90 90),Z1500,Z1500⟩,⟨Z2453,Z6461,Z2453,Z2453⟩,⟨(R Z3179 u64 64),Z7641,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z740,Z4547,Z740,Z740⟩,⟨(R u4 Z1828 4),Z5803,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2695,Z6734,Z2695,Z2695⟩,⟨Z3388,(R Z7753 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3725,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R Z1044 u22 22),(R Z5004 u15 15),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2042,(R Z6082 u108 108),Z2042,Z2042⟩,⟨(R u117 Z2845 117),(R Z7123 u108 108),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3884,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u86 Z1211 86),(R (R (R Z5321 u26 26) u90 90) u91 91),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R (R Z2265 u42 42) u48 48),Z6302,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 Z3000 57),Z7438,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4309 u26 26) u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1617 32),(R Z5458 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6525,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3244,(R Z7677 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z756,Z4636,Z756,Z756⟩,⟨(R u53 Z1885 53),Z5858,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2716,(R Z6838 u64 64),Z2716,Z2716⟩,⟨Z3446,(R (R Z7796 u31 31) u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3775,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1114 86),(R Z5043 u15 15),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2072,Z6157,Z2072,Z2072⟩,⟨Z2899,(R Z7243 u108 108),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z377 68),(R Z4088 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1364 u31 31),(R (R Z5352 u26 26) u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2345 u110 110),Z6342,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3052,(R Z7467 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z631 78),(R Z4368 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1706,Z5556,Z1706,Z1706⟩,⟨Z2613,(R (R Z6581 u31 31) u108 108),Z2613,Z2613⟩,⟨Z3301,(R Z7699 u31 31),Z3301,Z3301⟩⟩,⟨⟨(R u65 Z849 65),Z4717,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1945,(R Z5918 u31 31),Z1945,Z1945⟩,⟨(R u117 Z2738 117),Z6914,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3505,(R Z7832 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u91 91),(R (R (R Z4947 u15 15) u26 26) u90 90),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1986,Z5990,Z1986,Z1986⟩,⟨(R u53 Z2761 53),Z6989,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3827,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R Z1153 u31 31),(R Z5213 u91 91),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6214 u108 108),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u57 Z2929 57),(R (R Z7286 u64 64) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4244,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1470 u31 31),(R (R Z5387 u26 26) u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u112 Z2435 112),Z6410,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3105,(R Z7602 u31 31),Z3105,Z3105⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4504,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1802,Z5727,Z1802,Z1802⟩,⟨Z2671,(R Z6681 u108 108),Z2671,Z2671⟩,⟨Z3357,(R Z7728 u110 110),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3672,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4973 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2014,Z6042,Z2014,Z2014⟩,⟨(R u53 Z2817 53),(R Z7029 u108 108),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z315,Z3868,Z315,Z315⟩,⟨Z1178,Z5290,Z1178,Z1178⟩,⟨Z2232,Z6270,Z2232,Z2232⟩,⟨(R u121 Z2945 121),(R Z7378 u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z546,(R (R Z4293 u26 26) u90 90),Z546,Z546⟩,⟨(R u78 Z1536 78),(R (R Z5410 u26 26) u90 90),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 Z2500 112),Z6485,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3183,(R Z7653 u31 31),Z3183,Z3183⟩⟩,⟨⟨Z744,Z4592,Z744,Z744⟩,⟨(R u4 Z1836 4),Z5810,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2700,Z6782,Z2700,Z2700⟩,⟨Z3415,(R Z7763 u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3730,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5011 u15 15),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z2055 u48 48),Z6101,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2857,(R Z7151 u64 64),Z2857,Z2857⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3910 u26 26) u90 90),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1233 u96 96),(R (R (R Z5325 u26 26) u90 90) u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2295,Z6310,Z2295,Z2295⟩,⟨(R u57 Z3010 57),Z7442,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4316 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z5477 u91 91),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2576,(R Z6533 u31 31),Z2576,Z2576⟩,⟨Z3255,(R (R Z7684 u64 64) u110 110),Z3255,Z3255⟩⟩,⟨⟨(R u78 Z786 78),Z4677,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u117 Z1907 117),Z5864,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),(R Z6864 u108 108),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3472,(R Z7819 u110 110),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3784,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1118 86),(R Z5052 u15 15),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2083,Z6169,Z2083,Z2083⟩,⟨Z2906,Z7250,Z2906,Z2906⟩⟩,⟨⟨Z387,(R Z4108 u15 15),Z387,Z387⟩,⟨(R u32 Z1399 32),(R (R Z5358 u26 26) u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6353,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R Z3074 u64 64),(R Z7474 u108 108),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4388,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1738 u42 42),Z5582,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2639,Z6601,Z2639,Z2639⟩,⟨(R Z3312 u96 96),(R Z7703 u31 31),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z864,(R (R (R Z4921 u15 15) u26 26) u90 90),Z864,Z864⟩,⟨Z1951,Z5958,Z1951,Z1951⟩,⟨(R u117 Z2742 117),Z6934,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3538,(R (R Z7839 u64 64) u110 110),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R (R Z7850 u64 64) u110 110),(R u1 Z7 1)⟩,⟨(R u86 Z903 86),(R Z4929 u15 15),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1966,Z5969,Z1966,Z1966⟩,⟨(R u117 Z2748 117),Z6965,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3793,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1123 86),(R (R Z5196 u26 26) u90 90),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6182,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2911,(R (R Z7261 u31 31) u110 110),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4192 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1413 32),(R (R Z5365 u26 26) u90 90),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2413,Z6369,Z2413,Z2413⟩,⟨Z3087,(R Z7487 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u78 Z680 78),Z4469,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u106 Z1755 106),Z5694,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2657,Z6630,Z2657,Z2657⟩,⟨Z3325,Z7716,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R Z4952 u15 15) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2001,Z6002,Z2001,Z2001⟩,⟨(R u117 Z2784 117),(R (R Z7008 u31 31) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3833,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1158,Z5226,Z1158,Z1158⟩,⟨Z2193,Z6233,Z2193,Z2193⟩,⟨(R u121 Z2934 121),Z7304,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z493,(R (R Z4265 u26 26) u90 90),Z493,Z493⟩,⟨Z1485,(R (R Z5393 u26 26) u90 90),Z1485,Z1485⟩,⟨Z2441,Z6442,Z2441,Z2441⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7622 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z733,Z4524,Z733,Z733⟩,⟨Z1815,Z5746,Z1815,Z1815⟩,⟨Z2683,(R Z6705 u64 64),Z2683,Z2683⟩,⟨Z3376,(R Z7735 u31 31),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3684,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4991 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2025,Z6057,Z2025,Z2025⟩,⟨(R u53 Z2822 53),(R Z7036 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z328,Z3877,Z328,Z328⟩,⟨(R u32 Z1187 32),Z5304,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2237 u108 108),Z6286,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 Z2973 121),Z7427,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4302 u26 26) u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1599,(R (R Z5415 u26 26) u90 90),Z1599,Z1599⟩,⟨(R u112 (R Z2505 u108 108) 112),(R Z6498 u31 31),(R u112 (R Z2505 u108 108) 112),(R u112 (R Z2505 u108 108) 112)⟩,⟨Z3211,(R Z7658 u31 31),Z3211,Z3211⟩⟩,⟨⟨Z749,Z4612,Z749,Z749⟩,⟨(R u68 Z1854 68),Z5823,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2706,Z6818,Z2706,Z2706⟩,⟨Z3424,(R Z7780 u31 31),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3739,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R Z5027 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u112 Z2064 112),Z6117,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2883 u64 64),Z7191,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4057 u15 15) u26 26) u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R (R Z5332 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2318,Z6326,Z2318,Z2318⟩,⟨(R u57 Z3015 57),(R Z7454 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4336 u91 91),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u1 Z1663 1),(R Z5501 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,(R Z6549 u108 108),Z2598,Z2598⟩,⟨Z3261,Z7689,Z3261,Z3261⟩⟩,⟨⟨Z811,Z4692,Z811,Z811⟩,⟨(R u117 Z1917 117),Z5869,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2728 53),(R Z6876 u108 108),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3491,(R Z7824 u108 108),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3577,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R (R (R (R Z4937 u15 15) u26 26) u90 90) u91 91),Z938,Z938⟩,⟨(R Z1974 u110 110),Z5977,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2752 117),(R Z6973 u31 31),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3799,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1127 86),(R (R Z5202 u26 26) u90 90),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u121 Z2126 121),Z6193,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2918 57),(R Z7274 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4208,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z5370 u26 26) u90 90),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u112 Z2428 112),(R Z6381 u108 108),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3096,(R Z7545 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u78 Z686 78),Z4484,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1782,Z5704,Z1782,Z1782⟩,⟨Z2661,Z6646,Z2661,Z2661⟩,⟨Z3337,Z7721,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3637,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4961 u15 15) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2007,Z6022,Z2007,Z2007⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7019,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3854,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1163,Z5267,Z1163,Z1163⟩,⟨Z2204,Z6241,Z2204,Z2204⟩,⟨(R u121 Z2938 121),(R Z7342 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z520,(R (R Z4280 u26 26) u90 90),Z520,Z520⟩,⟨Z1497,(R (R Z5403 u26 26) u90 90),Z1497,Z1497⟩,⟨Z2445,Z6450,Z2445,Z2445⟩,⟨Z3158,(R Z7634 u31 31),Z3158,Z3158⟩⟩,⟨⟨Z737,Z4538,Z737,Z737⟩,⟨(R u4 Z1822 4),Z5792,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2691,Z6719,Z2691,Z2691⟩,⟨Z3384,(R Z7747 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3692,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5000 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2029,Z6069,Z2029,Z2029⟩,⟨(R u117 Z2836 117),(R Z7077 u108 108),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z333,Z3881,Z333,Z333⟩,⟨(R u32 Z1202 32),(R (R (R Z5316 u26 26) u90 90) u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2241,Z6297,Z2241,Z2241⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7434,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4306 u26 26) u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1603 u96 96),(R Z5422 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6513 u108 108),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7666 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z753,Z4632,Z753,Z753⟩,⟨Z1871,Z5837,Z1871,Z1871⟩,⟨Z2713,Z6829,Z2713,Z2713⟩,⟨Z3441,(R (R Z7791 u31 31) u110 110),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3750,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1107 86),(R Z5032 u15 15),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2068,Z6137,Z2068,Z2068⟩,⟨Z2892,Z7224,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z371 68),(R Z4073 u15 15),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1349,(R (R Z5337 u26 26) u90 90),Z1349,Z1349⟩,⟨Z2336,(R Z6334 u110 110),Z2336,Z2336⟩,⟨(R u121 Z3036 121),(R (R Z7460 u31 31) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4356 u91 91),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u65 Z1698 65),Z5540,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R Z6568 u64 64),Z2608,Z2608⟩,⟨Z3295,Z7695,Z3295,Z3295⟩⟩,⟨⟨(R u65 Z840 65),Z4706,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,Z5906,Z1937,Z1937⟩,⟨(R u53 Z2735 53),Z6904,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3498,(R (R Z7829 u64 64) u110 110),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,(R (R (R Z4943 u15 15) u26 26) u90 90),Z956,Z956⟩,⟨Z1981,Z5985,Z1981,Z1981⟩,⟨(R u53 Z2756 53),(R Z6983 u31 31),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3806,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1135,(R (R Z5206 u26 26) u90 90),Z1135,Z1135⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6206,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u57 Z2926 57),Z7280,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4220,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1452,(R (R Z5384 u26 26) u90 90),Z1452,Z1452⟩,⟨(R u112 Z2432 112),Z6405,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R Z3102 u108 108),Z7586,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u78 Z695 78),Z4497,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1790,Z5722,Z1790,Z1790⟩,⟨Z2666,Z6666,Z2666,Z2666⟩,⟨Z3352,(R Z7725 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3647,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R Z4968 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2011,Z6034,Z2011,Z2011⟩,⟨(R u53 Z2808 53),Z7025,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3861,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1175,Z5282,Z1175,Z1175⟩,⟨Z2215,Z6253,Z2215,Z2215⟩,⟨(R u121 Z2942 121),(R Z7352 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4289 u26 26) u90 90),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1504 32),(R (R Z5407 u26 26) u90 90),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 Z2488 112),Z6465,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨(R Z3180 u64 64),(R Z7642 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z741,Z4548,Z741,Z741⟩,⟨(R u4 Z1831 4),Z5804,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2697,Z6745,Z2697,Z2697⟩,⟨Z3390,(R Z7758 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3726,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5007 u15 15),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2046,Z6094,Z2046,Z2046⟩,⟨(R u117 Z2846 117),(R Z7124 u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3885,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u86 Z1212 86),(R (R (R Z5322 u26 26) u90 90) u91 91),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2266 u42 42),Z6305,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3001 57),(R Z7439 u108 108),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4310 u26 26) u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1618 32),(R Z5459 u91 91),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6526,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3245,(R Z7680 u108 108),Z3245,Z3245⟩⟩,⟨⟨Z758,Z4640,Z758,Z758⟩,⟨(R u117 Z1900 117),Z5859,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2717,(R Z6839 u31 31),Z2717,Z2717⟩,⟨Z3469,(R Z7807 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3776,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1115 86),(R Z5045 u15 15),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u112 Z2073 112),Z6161,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2902,Z7245,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z378 68),(R Z4089 u15 15),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1366 u31 31),(R (R Z5354 u26 26) u90 90),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2346 u110 110),(R Z6346 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3066,Z7468,Z3066,Z3066⟩⟩,⟨⟨(R u78 Z632 78),Z4376,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1712,Z5557,Z1712,Z1712⟩,⟨Z2623,(R (R Z6588 u31 31) u110 110),Z2623,Z2623⟩,⟨(R u112 Z3302 112),(R (R Z7700 u31 31) u108 108),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u65 Z851 65),Z4724,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1947,Z5953,Z1947,Z1947⟩,⟨(R u117 Z2739 117),Z6915,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3506,(R Z7834 u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u91 91),(R (R (R Z4948 u15 15) u26 26) u90 90),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1990,(R Z5993 u31 31),Z1990,Z1990⟩,⟨(R u117 Z2780 117),Z6990,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3828,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1154 u31 31),(R Z5214 u91 91),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6222,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2930 121),(R Z7287 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),Z4248,(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R Z1471 u31 31),(R (R Z5388 u26 26) u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u112 Z2436 112),(R Z6414 u31 31),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7604 u31 31) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4508,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1803,Z5728,Z1803,Z1803⟩,⟨Z2672,(R Z6682 u108 108),Z2672,Z2672⟩,⟨Z3359,(R (R Z7729 u64 64) u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3674,Z88,Z88⟩,⟨(R u68 Z1006 68),(R Z4975 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2016,Z6045,Z2016,Z2016⟩,⟨(R u53 Z2818 53),(R (R Z7030 u64 64) u108 108),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z321,Z3873,Z321,Z321⟩,⟨Z1179,Z5298,Z1179,Z1179⟩,⟨Z2233,(R Z6273 u108 108),Z2233,Z2233⟩,⟨Z2946,Z7381,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4296 u26 26) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R (R Z5411 u26 26) u90 90),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u112 (R (R Z2501 u108 108) u110 110) 112),Z6486,(R u112 (R (R Z2501 u108 108) u110 110) 112),(R u112 (R (R Z2501 u108 108) u110 110) 112)⟩,⟨(R Z3205 u110 110),(R Z7654 u31 31),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z745,Z4600,Z745,Z745⟩,⟨(R u4 Z1837 4),Z5811,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2701,Z6783,Z2701,Z2701⟩,⟨Z3417,(R (R Z7765 u64 64) u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3732,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),(R Z5021 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2056 u48 48),Z6105,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2859,Z7155,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z347 4),Z3926,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,(R (R (R Z5326 u26 26) u90 90) u91 91),Z1235,Z1235⟩,⟨Z2299,(R Z6314 u31 31),Z2299,Z2299⟩,⟨(R u57 Z3011 57),(R Z7443 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4321 u91 91),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5478 u91 91),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2581,(R Z6534 u31 31),Z2581,Z2581⟩,⟨Z3256,Z7685,Z3256,Z3256⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),Z4680,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u117 Z1909 117),Z5865,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2723 53),Z6866,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3473,Z7820,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3786,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1119 86),(R Z5053 u15 15),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u57 Z2095 57),Z6173,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2907,(R Z7252 u108 108),Z2907,Z2907⟩⟩,⟨⟨(R u1 Z389 1),(R Z4112 u15 15),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1400 32),(R (R Z5359 u26 26) u90 90),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6357,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨(R Z3075 u64 64),(R Z7480 u108 108),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z641,Z4392,Z641,Z641⟩,⟨(R u106 Z1743 106),Z5583,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2645,(R Z6609 u108 108),Z2645,Z2645⟩,⟨Z3317,(R (R Z7704 u31 31) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z4922 u15 15) u91 91),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1954,Z5961,Z1954,Z1954⟩,⟨(R u117 Z2743 117),Z6935,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3540,Z7840,Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28960 ok28960)
