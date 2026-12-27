import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s29379 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3457359) (lf 90119) (lf 90119)) (node (lf 12416524455) (lf 8264952088618760306734) (lf 12416524455) (lf 12416524455)) (node (lf 14698504387) (lf 124806918242330) (lf 14698504387) (lf 14698504387)) (node (lf 811051) (lf 8191075027137100775446) (lf 811051) (lf 811051))) (node (node (lf 7379454317793767374980) (lf 3473789) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 9371981916323250487348) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110881991) (lf 1022435873809694758) (lf 122610110881991) (lf 122610110881991)) (node (lf 8892402629997261095088) (lf 1044939574134423578) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12147925139) (lf 102263507337270) (lf 12147925139) (lf 12147925139)) (node (lf 34638441930791) (lf 1144034160575987790) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332690001999) (lf 1022438074980466758) (lf 53332690001999) (lf 53332690001999)) (node (lf 16712114393) (lf 972868784883204134) (lf 16712114393) (lf 16712114393))) (node (node (lf 6375858199) (lf 1035953267681312868) (lf 6375858199) (lf 6375858199)) (node (lf 12819243169) (lf 1022399588314824718) (lf 12819243169) (lf 12819243169)) (node (lf 1876069) (lf 7010483402019495477262) (lf 1876069) (lf 1876069)) (lf 3162391))) (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (node (lf 11611234467) (lf 1116988373153202222) (lf 11611234467) (lf 11611234467)) (node (lf 1062963874826322060) (lf 138003608223770) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1663147) (lf 7969822184643240591382) (lf 1663147) (lf 1663147))) (node (node (lf 11610988683) (lf 810742494416699399) (lf 11610988683) (lf 11610988683)) (node (lf 62125695688721) (lf 15301640246) (lf 62125695688721) (lf 62125695688721)) (node (lf 1777753) (lf 101161714024504) (lf 1777753) (lf 1777753)) (node (lf 2007219) (lf 8191147090228696973344) (lf 2007219) (lf 2007219))) (node (node (lf 5972893719) (lf 1026922978548154426) (lf 5972893719) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 139652607492186) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123710025195735) (lf 1044959923018727518) (lf 123710025195735) (lf 123710025195735)) (node (lf 208914994659388) (lf 999895880608219184) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 12013854883) (lf 8043564137036567134252) (lf 12013854883) (lf 12013854883)) (node (lf 1459205866317692932) (lf 1022435872199081998) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 108203214782563847118798918) (lf 8191183109130111352846) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326247))) (node (node (node (lf 581639) (lf 3178857) (lf 581639) (lf 581639)) (node (lf 90673421184014633310388236) (lf 837768490630168628) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 53331750412305) (lf 1130512368859136032) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211047) (lf 7969930271034297679894) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957263) (lf 1144008872278605868) (lf 5435957263) (lf 5435957263)) (node (lf 8855234388183685070992) (lf 981886979388588090) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1117015867454570648) (lf 107758783856700) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 958517) (lf 8191210140623480274976) (lf 958517) (lf 958517))) (node (node (lf 14564139161) (lf 14362386518) (lf 14564139161) (lf 14564139161)) (node (lf 11584834534455803985946) (lf 8265123247394833252438) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332689952801) (lf 999876089398919180) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089185) (lf 891817184522125372) (lf 2089185) (lf 2089185))) (node (node (lf 6641602578041397330052) (lf 837764093925867564) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963880284776317062) (lf 1130507970007253012) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 57731273498697) (lf 6124994653782087483412) (lf 57731273498697) (lf 57731273498697)) (lf 3424567))) (node (node (node (lf 598057) (lf 3359091) (lf 598057) (lf 598057)) (node (lf 34637904994343) (lf 125356405981236) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107586579) (lf 1022424878559035428) (lf 6107586579) (lf 6107586579)) (node (lf 62129454063665) (lf 855775192826560538) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 1144009971319816199) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337364) (lf 9371972912422530613306) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1126021967399051474) (lf 1022424880303865918) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 16712130791) (lf 828752495416639524) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228128795) (lf 17046741118) (lf 4228128795) (lf 4228128795)) (node (lf 69823216705591) (lf 1022405085738827788) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890961569) (lf 8117243010447808053262) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227913) (lf 7969930293024530235454) (lf 3227913) (lf 3227913))) (node (node (lf 1035920284480454790) (lf 125355869110316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490512069) (lf 137998776107030) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899593) (lf 828744798566563862) (lf 136904835899593) (lf 136904835899593)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 95662746550318) (lf 15637749925) (lf 15637749925)) (node (lf 14027415693) (lf 16844816410) (lf 14027415693) (lf 14027415693)) (node (lf 1941731) (lf 7010510428015306260502) (lf 1941731) (lf 1941731))) (node (node (lf 5033271307) (lf 3383707) (lf 5033271307) (lf 5033271307)) (node (lf 131403384938639) (lf 981886979388424246) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415255) (lf 1022418282294476848) (lf 135804250415255) (lf 135804250415255)) (node (lf 958515) (lf 1044957166320730138) (lf 958515) (lf 958515))) (node (node (lf 3691192343) (lf 1105974) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855654) (lf 1144046255204073550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510338127) (lf 1022435876628267088) (lf 6510338127) (lf 6510338127)) (node (lf 136905641107641) (lf 8191210143922015158310) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6509830161) (lf 1144039658738401380) (lf 6509830161) (lf 6509830161)) (node (lf 1515697) (lf 1022407284896333838) (lf 1515697) (lf 1515697)) (node (lf 107598678076771388835266596) (lf 8117288046444081840142) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211553))) (node (node (node (lf 106501) (lf 3490145) (lf 106501) (lf 106501)) (node (lf 12550791339) (lf 123156980039726) (lf 12550791339) (lf 12550791339)) (node (lf 44535523139599) (lf 747685505717813280) (lf 44535523139599) (lf 44535523139599)) (node (lf 925805) (lf 891795194289553430) (lf 925805) (lf 925805))) (node (node (lf 1171471) (lf 837764092583575559) (lf 1171471) (lf 1171471)) (node (lf 11216124826914795094032) (lf 17046683702) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526963769417) (lf 1022424879901212728) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023603) (lf 7969822190140798730272) (lf 2023603) (lf 2023603))) (node (node (lf 3825475609) (lf 1116994971229945914) (lf 3825475609) (lf 3825475609)) (node (lf 12416622761) (lf 136354475212896) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621479638) (lf 6493974566855176880140) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1720444884563640414) (lf 8191246178216592326704) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 55528357437477) (lf 6862999537914772619308) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369543875) (lf 1130525561790906382) (lf 15369543875) (lf 15369543875)) (node (lf 135805324288199) (lf 999877188910546958) (lf 135805324288199) (lf 135805324288199)) (lf 3457327))) (node (node (node (lf 1630343) (lf 3309929) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 102266661453876) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078722576) (lf 1022438072430329888) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523735143) (lf 8560289131788860375062) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288604689) (lf 95666437734446) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 117660227125306) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 114355853721660) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 7969930276531855818784) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426299748362) (lf 15033475168) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1126004372998078634) (lf 9150666042126304673878) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332287299617) (lf 8191020979543525720078) (lf 53332287299617) (lf 53332287299617)) (node (lf 1974497) (lf 1044939574134423612) (lf 1974497) (lf 1974497))) (node (node (lf 8412526040113757855876) (lf 8264979109117012951084) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035945575395639430) (lf 1022435872601735188) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642341) (lf 999880487445151764) (lf 66528037642341) (lf 66528037642341)) (lf 3211577))) (node (node (node (lf 1384583) (lf 3252619) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 8043744285419708792884) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 1022438072698765348) (lf 14698569923) (lf 14698569923)) (node (lf 13577312604388730732592) (lf 936845484885409818) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812127763) (lf 12080685108) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 14630469710) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810525) (lf 1022439173955239998) (lf 1810525) (lf 1810525)) (node (lf 16577781975) (lf 8191210142822503530532) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375612439) (lf 1035945571099918422) (lf 6375612439) (lf 6375612439)) (node (lf 4228309039) (lf 1022418279878557708) (lf 4228309039) (lf 4228309039)) (node (lf 123709622460577) (lf 747675606019424270) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178765) (lf 8191327250706466537534) (lf 3178765) (lf 3178765))) (node (node (lf 2751782949) (lf 139649520484396) (lf 2751782949) (lf 2751782949)) (node (lf 14027399365) (lf 1022425977131155478) (lf 14027399365) (lf 14027399365)) (node (lf 8855486620552901755048) (lf 972859988789903382) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293529) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034123428) (lf 1144009971319881774) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027366541) (lf 138001997414426) (lf 14027366541) (lf 14027366541)) (node (lf 1958115) (lf 6789194535126662774806) (lf 1958115) (lf 1958115))) (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 1144016568389681206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653068439) (lf 1022421580829409328) (lf 135804653068439) (lf 135804653068439)) (node (lf 811091) (lf 6494001599448057430048) (lf 811091) (lf 811091))) (node (node (lf 83573018345606) (lf 131950321729590) (lf 83573018345606) (lf 83573018345606)) (node (lf 1515577) (lf 131955757547606) (lf 1515577) (lf 1515577)) (node (lf 6376087639) (lf 1130525566220091472) (lf 6376087639) (lf 6376087639)) (node (lf 136904835801273) (lf 828759092486406192) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1319057) (lf 1144040758115811430) (lf 1319057) (lf 1319057)) (node (lf 1597507) (lf 1022418280012775438) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 7010510423617259749390) (lf 128108474179749) (lf 128108474179749)) (lf 3195173))) (node (node (node (lf 1155205) (lf 3424613) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 139649654702126) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 1022418281220735008) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 892973) (lf 7305766419586253045782) (lf 892973) (lf 892973))) (node (node (lf 783705509597364358) (lf 11543830572) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702697) (lf 1144037459110920246) (lf 11879702697) (lf 11879702697)) (node (lf 12691900407449987383320) (lf 1022435875017654328) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1859763) (lf 936836688792485920) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 119855827861582) (lf 10805780631) (lf 10805780631)) (node (lf 136901614280857) (lf 136354743648356) (lf 136901614280857) (lf 136901614280857)) (node (lf 139653010940118) (lf 7010501415318493364236) (lf 139653010940118) (lf 139653010940118)) (node (lf 14093884494345342271550) (lf 855785088431390776) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88255274414891845003001860) (lf 8043591158634331406380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630151028807) (lf 137998641610772) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394310) (lf 8191210130727875624974) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244337))) (node (node (node (lf 335879) (lf 3441003) (lf 335879) (lf 335879)) (node (lf 792728653582860428) (lf 8412553066105004310580) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206673) (lf 1044959918857977888) (lf 15101206673) (lf 15101206673)) (node (lf 8523735087) (lf 855771894291628058) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715087) (lf 963865986829303854) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 126456320278586) (lf 12550824099) (lf 12550824099)) (node (lf 50033349713947) (lf 124809065988156) (lf 50033349713947) (lf 50033349713947)) (node (lf 8121147479) (lf 8191327234213792120864) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832279693) (lf 15436128358) (lf 14832279693) (lf 14832279693)) (node (lf 33539064504365) (lf 9150621013826612281444) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321437) (lf 6493929531958414721038) (lf 15101321437) (lf 15101321437)) (node (lf 3227907) (lf 972891874627551292) (lf 3227907) (lf 3227907))) (node (node (lf 56628540203047) (lf 11543363628) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 124804636295190) (lf 5973286983) (lf 5973286983)) (node (lf 108807456308923179341512744) (lf 7010510426915794632724) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359035))) (node (node (node (lf 1384581) (lf 3449251) (lf 1384581) (lf 1384581)) (node (lf 97318524510375) (lf 8486511179185817124916) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232775721031) (lf 1022413883576811558) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507057856721) (lf 999900278654697498) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013723795) (lf 1026919680013271092) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 16643981390) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101305051) (lf 1022431477776384068) (lf 15101305051) (lf 15101305051)) (node (lf 13872496543863466164280) (lf 792724797909237798) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812127759) (lf 1035947770123173978) (lf 1812127759) (lf 1812127759)) (node (lf 12819325103) (lf 1022424876948422668) (lf 12819325103) (lf 12819325103)) (node (lf 827491) (lf 936826793187557390) (lf 827491) (lf 827491)) (node (lf 3293453) (lf 8191327255104513048646) (lf 3293453) (lf 3293453))) (node (node (lf 3288670245) (lf 8855473077860397006892) (lf 3288670245) (lf 3288670245)) (node (lf 15638077641) (lf 1130524462816133142) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 6493974572352735019030) (lf 909421) (lf 909421)) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 3959808043) (lf 981880382318821422) (lf 3959808043) (lf 3959808043)) (node (lf 14832672909) (lf 138003205521434) (lf 14832672909) (lf 14832672909)) (node (lf 1859787) (lf 7969786155846221561878) (lf 1859787) (lf 1859787))) (node (node (lf 1206973497100812292) (lf 117656804573189) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1450033) (lf 139646433083446) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 1022435874480783408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023669) (lf 792721499374354464) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 139646903238710) (lf 1253401) (lf 1253401)) (node (lf 66524279136297) (lf 125358956118106) (lf 66524279136297) (lf 66524279136297)) (node (lf 69825364418639) (lf 1130525566756962392) (lf 69825364418639) (lf 69825364418639)) (node (lf 2056379) (lf 891809487940714544) (lf 2056379) (lf 2056379))) (node (node (lf 2617548835) (lf 6641611587432091074604) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1022424877082640398) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 7010555459613533536270) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3408231) (lf 1105927) (lf 1105927)) (node (lf 33538393350157) (lf 9371972905825460846638) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712209) (lf 1022421579755667488) (lf 1712209) (lf 1712209)) (node (lf 1941733) (lf 8191210135125922136086) (lf 1941733) (lf 1941733))) (node (node (lf 1187857) (lf 1035922481355735084) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 1144040757645852726) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930377) (lf 1044959920468590648) (lf 136904298930377) (lf 136904298930377)) (node (lf 991349) (lf 1044923081459990560) (lf 991349) (lf 991349))) (node (node (lf 12416393365) (lf 131950455947342) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 139653412798566) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 7010555458514021908492) (lf 53332690051153) (lf 53332690051153)) (node (lf 9408965512754617893054) (lf 7969930289725995352120) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99517413531813) (lf 9371756731943835041836) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 1022413882368851988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 8191291195521168441358) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375413))) (node (node (node (lf 335889) (lf 3408241) (lf 335889) (lf 335889)) (node (lf 1062944631225090188) (lf 1144013269854961716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069898621072) (lf 1022418281489170468) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17114718439) (lf 999887084514967578) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 1116988374025961518) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286613) (lf 9371909862027747311674) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765561280206010400794) (lf 124809468690492) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 8523800631) (lf 792723698397610020) (lf 8523800631) (lf 8523800631))) (node (node (lf 14765162636) (lf 16107044871) (lf 14765162636) (lf 14765162636)) (node (lf 1423171021246464044) (lf 1022395190134030348) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 123710025113761) (lf 7231799294908138962958) (lf 123710025113761) (lf 123710025113761)) (node (lf 3514795) (lf 999920069864292412) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120685952419553286) (lf 1144008871808450604) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047028805) (lf 1022413882503069718) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803303) (lf 8191237155624174780436) (lf 136905372803303) (lf 136905372803303)) (lf 3506491))) (node (node (node (lf 1646737) (lf 3375485) (lf 1646737) (lf 1646737)) (node (lf 97318524477583) (lf 9150611980239078457396) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038389123694614) (lf 1022421580158320678) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175145169) (lf 936853181466918938) (lf 16175145169) (lf 16175145169))) (node (node (lf 10182836929063844724740) (lf 1035926879402246196) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002839869819446395028) (lf 1144031961552699470) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690034775) (lf 1130525565414785092) (lf 53332690034775) (lf 53332690034775)) (node (lf 136905775456473) (lf 828753594928267302) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6375563279) (lf 1035951066443415559) (lf 6375563279) (lf 6375563279)) (node (lf 139650796044462) (lf 1022439170599796748) (lf 139650796044462) (lf 139650796044462)) (node (lf 1876195) (lf 1044913185855062030) (lf 1876195) (lf 1876195)) (node (lf 3227925) (lf 8191327260602071187536) (lf 3227925) (lf 3227925))) (node (node (lf 7046832169) (lf 6862999539014284247086) (lf 7046832169) (lf 7046832169)) (node (lf 12175256455500754599946) (lf 124805307432986) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 909411) (lf 7231844335302459260950) (lf 909411) (lf 909411)) (lf 3293511))))) (node (node (node (node (node (lf 155655) (lf 3490127) (lf 155655) (lf 155655)) (node (lf 15637749927) (lf 8486313017503677579310) (lf 15637749927) (lf 15637749927)) (node (lf 14698504331) (lf 138001057775642) (lf 14698504331) (lf 14698504331)) (node (lf 614443) (lf 8560009908611962896406) (lf 614443) (lf 614443))) (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 9150666023434607001652) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110881943) (lf 1022438072832983078) (lf 122610110881943) (lf 122610110881943)) (node (lf 974965) (lf 972891874627551258) (lf 974965) (lf 974965))) (node (node (lf 12147957909) (lf 8926117942) (lf 12147957909) (lf 12147957909)) (node (lf 34638441930775) (lf 1080987063388209230) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825498701911) (lf 1022439174492110918) (lf 69825498701911) (lf 69825498701911)) (node (lf 16712114361) (lf 999890383050080294) (lf 16712114361) (lf 16712114361))) (node (node (lf 6375858191) (lf 1080989263820882020) (lf 6375858191) (lf 6375858191)) (node (lf 1564849) (lf 124804099424270) (lf 1564849) (lf 1564849)) (node (lf 57731139018789) (lf 7231844330904412749838) (lf 57731139018789) (lf 57731139018789)) (lf 3277079))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 12550774955) (lf 1144009971320078382) (lf 12550774955) (lf 12550774955)) (node (lf 1062970472298791052) (lf 127558583386138) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 9224444023323630321834) (lf 8117396137233185439766) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11611021453) (lf 94566925910060) (lf 11611021453) (lf 11611021453)) (node (lf 62125695672361) (lf 15435874358) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769431) (lf 124806918275128) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 8560081971703559094304) (lf 2056439) (lf 2056439))) (node (node (lf 2214797333) (lf 1035930177937129530) (lf 2214797333) (lf 2214797333)) (node (lf 11511308765289750364184) (lf 125359358771296) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 140202833862875) (lf 1130531064717836382) (lf 140202833862875) (lf 140202833862875)) (node (lf 208914457788476) (lf 1044931877553012784) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 1351717) (lf 9150368781461153497132) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 1022438071222370318) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 855761998687207438) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457325))) (node (node (node (lf 1171591) (lf 3211625) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 12080037940) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843434513) (lf 1022431475360464928) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523751535) (lf 8191291199919214952470) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731789) (lf 95666437537838) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1026922976333381690) (lf 1466419) (lf 1466419)) (node (lf 1117012018962432152) (lf 124807723647036) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7852564533) (lf 8560145022098342395936) (lf 7852564533) (lf 7852564533))) (node (node (lf 6107127827) (lf 14362402902) (lf 6107127827) (lf 6107127827)) (node (lf 11584825526706189451290) (lf 9371927891819419615318) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332555800657) (lf 8191210129628363997196) (lf 53332555800657) (lf 53332555800657)) (node (lf 16712081633) (lf 936853181466918972) (lf 16712081633) (lf 16712081633))) (node (node (lf 8412490009117514285188) (lf 102266124582956) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035937878814244998) (lf 1022424877485293588) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498665) (lf 6789077440436839301140) (lf 57731273498665) (lf 57731273498665)) (lf 3473719))) (node (node (node (lf 79791760605869320014184452) (lf 3391859) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 131953475846196) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 1022425978070679588) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992464) (lf 999890383049900058) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 1144009971924451374) (lf 1204243) (lf 1204243)) (node (lf 93091568007182266614972436) (lf 9372026955618059157562) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1126021967399051466) (lf 1022431477373730878) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 16712130775) (lf 8560118002699601379364) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375612443) (lf 17046683655) (lf 6375612443) (lf 6375612443)) (node (lf 4228341807) (lf 1022407284762116108) (lf 4228341807) (lf 4228341807)) (node (lf 15101305041) (lf 8191029986742780477454) (lf 15101305041) (lf 15101305041)) (node (lf 3260681) (lf 8117504245614475083838) (lf 3260681) (lf 3260681))) (node (node (lf 1035923583082487942) (lf 126455380754476) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027399367) (lf 855766399216762902) (lf 14027399367) (lf 14027399367)) (node (lf 136904835899561) (lf 82467398828054) (lf 136904835899561) (lf 136904835899561)) (lf 3547567)))) (node (node (node (node (lf 286731) (lf 3211609) (lf 286731) (lf 286731)) (node (lf 12416589993) (lf 11677384750) (lf 12416589993) (lf 12416589993)) (node (lf 14832722061) (lf 124807320944666) (lf 14832722061) (lf 14832722061)) (node (lf 2056429) (lf 8117315072439892623382) (lf 2056429) (lf 2056429))) (node (node (lf 1812062219) (lf 3408255) (lf 1812062219) (lf 1812062219)) (node (lf 131404458745999) (lf 1008908577555300406) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609976631447) (lf 96763667513392) (lf 122609976631447) (lf 122609976631447)) (node (lf 974947) (lf 6493992592248802672672) (lf 974947) (lf 974947))) (node (node (lf 5838921751) (lf 123154362794038) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 119861129461846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523620447) (lf 1130522267685158992) (lf 8523620447) (lf 8523620447)) (node (lf 16712016089) (lf 8560145025396877279270) (lf 16712016089) (lf 16712016089))) (node (node (lf 1297089471455625232) (lf 1080990363332509798) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1515681) (lf 747675610113163278) (lf 1515681) (lf 1515681)) (node (lf 130307766132901) (lf 8191075022739054264334) (lf 130307766132901) (lf 130307766132901)) (lf 3244321))) (node (node (node (lf 172037) (lf 3514795) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 125356003328046) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784583) (lf 1022408385615937568) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194605) (lf 936831191234347030) (lf 7584194605) (lf 7584194605))) (node (node (lf 3154255887) (lf 11543085061) (lf 3154255887) (lf 3154255887)) (node (lf 11216124826914660876304) (lf 1035945568885194806) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12691792317210438467608) (lf 1022425979412856888) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056403) (lf 8191183119025716002848) (lf 2056403) (lf 2056403))) (node (node (lf 5972959257) (lf 1089614) (lf 5972959257) (lf 5972959257)) (node (lf 12416622745) (lf 139653010145376) (lf 12416622745) (lf 12416622745)) (node (lf 123160269373654) (lf 7674566187574735667212) (lf 123160269373654) (lf 123160269373654)) (node (lf 1720444884563640382) (lf 7969930285327948841008) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 55528894341157) (lf 810742496161595436) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576645) (lf 1044959917650018318) (lf 15369576645) (lf 15369576645)) (node (lf 135805324288167) (lf 7674701296663068655630) (lf 135805324288167) (lf 135805324288167)) (lf 3506479))) (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (node (lf 97318390243469) (lf 7896044232040197341236) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206729) (lf 1130524463487221792) (lf 15101206729) (lf 15101206729)) (node (lf 7449927759) (lf 792721498568917018) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436088337) (lf 95666571952174) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 119859250413626) (lf 12550840499) (lf 12550840499)) (node (lf 52233044189267) (lf 124808529051708) (lf 52233044189267) (lf 52233044189267)) (node (lf 136355885383860) (lf 8117504229121800667168) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 10805747853) (lf 15033171975) (lf 10805747853) (lf 10805747853)) (node (lf 137451705688242) (lf 8855446081551400173658) (lf 137451705688242) (lf 137451705688242)) (node (lf 12986944728738600517712) (lf 675618011176157198) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139654621692128) (lf 999906875724562492) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 1368103) (lf 8855274919476792344620) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1022438071625023508) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 6493974571253223391252) (lf 66527500738601) (lf 66527500738601)) (lf 3227961))) (node (node (node (lf 1646727) (lf 3375481) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 8265105214304626065460) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569875) (lf 1022439172210409508) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074449) (lf 972874282441244698) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10134659219) (lf 12080021511) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 15033172046) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321755) (lf 1130525565012131902) (lf 6510321755) (lf 6510321755)) (node (lf 2039929) (lf 8191246171619522560036) (lf 2039929) (lf 2039929))) (node (node (lf 4228128783) (lf 1080981567373705302) (lf 4228128783) (lf 4228128783)) (node (lf 69823216672815) (lf 76972458213388) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101272225) (lf 792711602964217870) (lf 15101272225) (lf 15101272225)) (node (lf 3195149) (lf 8191345265104976052286) (lf 3195149) (lf 3195149))) (node (node (lf 3288670247) (lf 8265123224305089069100) (lf 3288670247) (lf 3288670247)) (node (lf 14564270277) (lf 1022431474689376278) (lf 14564270277) (lf 14564270277)) (node (lf 9150634525732254580904) (lf 990874387567820822) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 102266258800686) (lf 1400875) (lf 1400875)) (node (lf 14832771213) (lf 124808529051674) (lf 14832771213) (lf 14832771213)) (node (lf 2056431) (lf 792716001816215574) (lf 2056431) (lf 2056431))) (node (node (lf 909820592747806859) (lf 94567060045829) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8781505959783715651726) (lf 639030) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804116066455) (lf 1022424879364341808) (lf 135804116066455) (lf 135804116066455)) (node (lf 811059) (lf 8191102054232423186464) (lf 811059) (lf 811059))) (node (node (lf 963853893275631750) (lf 131950455947318) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772813353) (lf 136353804124246) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364451407) (lf 1044959922079203408) (lf 69825364451407) (lf 69825364451407)) (node (lf 9187586568371679461560) (lf 8560118009296671146032) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15100813457) (lf 1144040758250029158) (lf 15100813457) (lf 15100813457)) (node (lf 4765294659) (lf 78071969841166) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 8117315068041846112270) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227941))) (node (node (node (lf 1220741) (lf 3457381) (lf 1220741) (lf 1220741)) (node (lf 33538393350187) (lf 8486484154289517969454) (lf 33538393350187) (lf 33538393350187)) (node (lf 100949364644900102929465358) (lf 87967574491168) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 7674701301061115166742) (lf 16175177957) (lf 16175177957))) (node (node (lf 79174434898054) (lf 1026915281966759980) (lf 79174434898054) (lf 79174434898054)) (node (lf 11879702673) (lf 1035953265466703926) (lf 11879702673) (lf 11879702673)) (node (lf 136904298930391) (lf 1022438074040942648) (lf 136904298930391) (lf 136904298930391)) (node (lf 1728691) (lf 972865486348320800) (lf 1728691) (lf 1728691))) (node (node (lf 12416393367) (lf 125353251864654) (lf 12416393367) (lf 12416393367)) (node (lf 16711622825) (lf 139653278580836) (lf 16711622825) (lf 16711622825)) (node (lf 139652943790294) (lf 8191093036038052151308) (lf 139652943790294) (lf 139652943790294)) (node (lf 17114783935) (lf 990893079265771576) (lf 17114783935) (lf 17114783935))) (node (node (lf 99517145063587) (lf 8264952087519248678956) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630687899719) (lf 1022405086275698708) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 8560145012202737745934) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260721))) (node (node (node (lf 598023) (lf 3457387) (lf 598023) (lf 598023)) (node (lf 1062946280693907620) (lf 8855274923874838855732) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174948497) (lf 1130531060557086752) (lf 16174948497) (lf 16174948497)) (node (lf 7449731119) (lf 936836688792256538) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456911) (lf 1026916381478387758) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 131953878499386) (lf 12550824083) (lf 12550824083)) (node (lf 12765570287955625001034) (lf 120952923586620) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 8121147447) (lf 8191345248612301635616) (lf 8121147447) (lf 8121147447))) (node (node (lf 10738630796) (lf 15436144742) (lf 10738630796) (lf 10738630796)) (node (lf 4094124085) (lf 9371981942711529554020) (lf 4094124085) (lf 4094124085)) (node (lf 15101321433) (lf 6789077437138304417806) (lf 15101321433) (lf 15101321433)) (node (lf 3260675) (lf 999913472794427452) (lf 3260675) (lf 3260675))) (node (node (lf 88858040197222780681601030) (lf 981879282807193644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 1022405086409916438) (lf 7047028807) (lf 7047028807)) (node (lf 108807751456828358694338600) (lf 792714902304587796) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391803))) (node (node (node (lf 1646725) (lf 3473785) (lf 1646725) (lf 1646725)) (node (lf 105015240155307) (lf 9371954894725486215220) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232775720983) (lf 1022418281623388198) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175177937) (lf 104457765879834) (lf 16175177937) (lf 16175177937))) (node (node (lf 14161207443) (lf 1026919677798285319) (lf 14161207443) (lf 14161207443)) (node (lf 828761849185206420) (lf 17046683726) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1810651) (lf 1022435875822960708) (lf 1810651) (lf 1810651)) (node (lf 13872496543863466033208) (lf 8117360117232259432486) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228079639) (lf 1080983766396960858) (lf 4228079639) (lf 4228079639)) (node (lf 17114325179) (lf 1022425976460066828) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 972855590743392270) (lf 843875) (lf 843875)) (node (lf 3326221) (lf 8191345269503022563398) (lf 3326221) (lf 3326221))) (node (node (lf 3825541157) (lf 9150620983040286703660) (lf 3825541157) (lf 3825541157)) (node (lf 15638143177) (lf 1022439171270885398) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 6789122477532624715798) (lf 893027) (lf 893027)) (lf 3211591)))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 3959775267) (lf 1026916379263615022) (lf 3959775267) (lf 3959775267)) (node (lf 15906611341) (lf 124809334456346) (lf 15906611341) (lf 15906611341)) (node (lf 1859755) (lf 8191147084731138834454) (lf 1859755) (lf 1859755))) (node (node (lf 1206988890464952324) (lf 119855827861509) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 26941189365801) (lf 14362001462) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076770979996205891734) (lf 1022438073504071728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056437) (lf 7010555469509138186272) (lf 2056437) (lf 2056437))) (node (node (lf 1677910037) (lf 139647037456438) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136281) (lf 126458467762266) (lf 66524279136281) (lf 66524279136281)) (node (lf 6376054863) (lf 1044959922616074328) (lf 6376054863) (lf 6376054863)) (node (lf 7852499005) (lf 936845484885508144) (lf 7852499005) (lf 7852499005))) (node (node (lf 11208532131) (lf 783720896786710572) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1022425976594284558) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 8117360104038119899150) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211559))) (node (node (node (lf 122887) (lf 3424615) (lf 122887) (lf 122887)) (node (lf 59927477755949) (lf 9371981913024715604014) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750412361) (lf 1022424878290599968) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676909) (lf 8560145016600784257046) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973581) (lf 1080958476085460999) (lf 1140973581) (lf 1140973581)) (node (lf 16174686381) (lf 1144046255204073526) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930329) (lf 104460248924220) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131109) (lf 7674701306558673305632) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563877013) (lf 136348368306254) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399003) (lf 136355548954736) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690051105) (lf 7674638245168773726220) (lf 53332690051105) (lf 53332690051105)) (node (lf 17114800369) (lf 8191291218610912624696) (lf 17114800369) (lf 17114800369))) (node (node (lf 125905692598437) (lf 837764092583657516) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 1022418280415428628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 8191327224318187470862) (lf 1908841) (lf 1908841)) (lf 3424565))) (node (node (node (lf 598033) (lf 3441009) (lf 598033) (lf 598033)) (node (lf 1062946280693858444) (lf 117659824472116) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 90166597746724) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 1044923081459761178) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 1116988374160179246) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 8265123232001670463546) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765570287405265141786) (lf 138003608223804) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 7986798679) (lf 7010555471708161441828) (lf 7986798679) (lf 7986798679))) (node (node (lf 120957017686156) (lf 16107233392) (lf 120957017686156) (lf 120957017686156)) (node (lf 1564735) (lf 1022398488668962828) (lf 1564735) (lf 1564735)) (node (lf 15101321377) (lf 7305586271203111387150) (lf 15101321377) (lf 15101321377)) (node (lf 3383707) (lf 1044957166320730172) (lf 3383707) (lf 3383707))) (node (node (lf 96218610196643) (lf 117659287601196) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973352521) (lf 1022418280549646358) (lf 5973352521) (lf 5973352521)) (node (lf 136904835915977) (lf 8191327227616722354196) (lf 136904835915977) (lf 136904835915977)) (lf 3522875))) (node (node (node (lf 1384601) (lf 3391869) (lf 1384601) (lf 1384601)) (node (lf 131403519221927) (lf 9371972909123995729972) (lf 131403519221927) (lf 131403519221927)) (node (lf 122610110882003) (lf 1022424878693253158) (lf 122610110882003) (lf 122610110882003)) (node (lf 16175145137) (lf 972881979022753818) (lf 16175145137) (lf 16175145137))) (node (node (lf 1243006692703223812) (lf 1144013269854748677) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1098977826827436180) (lf 1008926169741606990) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332690034767) (lf 1044959921273897028) (lf 53332690034767) (lf 53332690034767)) (node (lf 136905775456441) (lf 8117396146029278461990) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375858203) (lf 1080987063388209159) (lf 6375858203) (lf 6375858203)) (node (lf 12819308721) (lf 1130525561656688652) (lf 12819308721) (lf 12819308721)) (node (lf 1892579) (lf 6493974567954688507918) (lf 1892579) (lf 1892579)) (node (lf 3277077) (lf 8191345275000580702288) (lf 3277077) (lf 3277077))) (node (node (lf 7046897705) (lf 810743595673223214) (lf 7046897705) (lf 7046897705)) (node (lf 1663171) (lf 124805575901210) (lf 1663171) (lf 1663171)) (node (lf 909387) (lf 7674566193072293806102) (lf 909387) (lf 909387)) (lf 3342663))))) (node (node (node (node (node (lf 286727) (lf 3244369) (lf 286727) (lf 286727)) (node (lf 11879653541) (lf 9371756733043346669614) (lf 11879653541) (lf 11879653541)) (node (lf 14027415749) (lf 6644269082) (lf 14027415749) (lf 14027415749)) (node (lf 13355938164704931299370) (lf 8191093041535610290198) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1006739467) (lf 3539325) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904783) (lf 102259816349750) (lf 105015105904783) (lf 105015105904783)) (node (lf 135804250415303) (lf 1130525563401519142) (lf 135804250415303) (lf 135804250415303)) (node (lf 958563) (lf 999913472794427418) (lf 958563) (lf 958563))) (node (node (lf 810731505810817156) (lf 9060335670) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772698647) (lf 1144037459110920270) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338135) (lf 1130525565549002822) (lf 6510338135) (lf 6510338135)) (node (lf 136905641238745) (lf 1044926379994873894) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10551960982613844508686) (lf 1117018060839911524) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1564833) (lf 720654012348891150) (lf 1564833) (lf 1564833)) (node (lf 107598678076773038304280644) (lf 7674566188674247294990) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162395))) (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (node (lf 11611234443) (lf 117659421818926) (lf 11611234443) (lf 11611234443)) (node (lf 1062970471896088716) (lf 1022407286104293408) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1941613) (lf 8191183113528157863958) (lf 1941613) (lf 1941613))) (node (node (lf 1187981) (lf 837764092583575557) (lf 1187981) (lf 1187981)) (node (lf 62125695672337) (lf 16107044918) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348761) (lf 1022421581366280248) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023651) (lf 828750296393383968) (lf 2023651) (lf 2023651))) (node (node (lf 3825410069) (lf 1080966174076698682) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289750265880) (lf 126458870415456) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 140202833862871) (lf 8190993956846249820172) (lf 140202833862871) (lf 140202833862871)) (node (lf 1711431637323710524) (lf 8117423173124600873008) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 29140078338083) (lf 9371729710346070769708) (lf 29140078338083) (lf 29140078338083)) (node (lf 1459221259480481796) (lf 999877189246369806) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 108203214782563297027211302) (lf 936826793187835918) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522861))) (node (node (node (lf 1237127) (lf 3228009) (lf 1237127) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 1144013269854765108) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396644407632502259728) (lf 1130517866417356832) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7584211023) (lf 8191327228716233981974) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473613) (lf 95666571755566) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1116994970222968890) (lf 3691421747) (lf 3691421747)) (node (lf 9150593986187843141784) (lf 108858295500860) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712114405) (lf 8191237162221244547104) (lf 16712114405) (lf 16712114405))) (node (node (lf 6107127819) (lf 14630821978) (lf 6107127819) (lf 6107127819)) (node (lf 11584834533905444192282) (lf 9371954913417183887446) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332555800609) (lf 8191246158425383026700) (lf 53332555800609) (lf 53332555800609)) (node (lf 2040049) (lf 972881979022753852) (lf 2040049) (lf 2040049))) (node (node (lf 8412526037914533249156) (lf 7896044227642150830124) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 1022425976996937748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 7010438369321756573716) (lf 66528037642343) (lf 66528037642343)) (lf 3522871))) (node (node (node (lf 1187975) (lf 3424627) (lf 1187975) (lf 1187975)) (node (lf 34637904994319) (lf 136351522422836) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 1022431475628900388) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992432) (lf 96761050169370) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1543675923) (lf 98964972421172) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 9372062984415078187066) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1126020867820241098) (lf 1130517868430622782) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17114783975) (lf 855774093315112996) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214780943) (lf 17046757502) (lf 2214780943) (lf 2214780943)) (node (lf 69823216705583) (lf 1022408384273760268) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101304993) (lf 8559964868217642598414) (lf 15101304993) (lf 15101304993)) (node (lf 3293449) (lf 8191291221909447508030) (lf 3293449) (lf 3293449))) (node (node (lf 1035923583015338118) (lf 131952938975276) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270279) (lf 1022421579084578838) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579048063176) (lf 855766396733440022) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178821)))) (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 15637815465) (lf 981880382318624814) (lf 15637815465) (lf 15637815465)) (node (lf 14832771269) (lf 124807723647002) (lf 14832771269) (lf 14832771269)) (node (lf 1941707) (lf 8191102048734865047574) (lf 1941707) (lf 1941707))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 1026922976333217846) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 118211661586583) (lf 124806381404208) (lf 118211661586583) (lf 118211661586583)) (node (lf 974931) (lf 8191093047033168429088) (lf 974931) (lf 974931))) (node (node (lf 84023517546404981246148614) (lf 125353251864630) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104703966975552176150) (lf 123159664394326) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232909938767) (lf 1022438075651555408) (lf 52232909938767) (lf 52232909938767)) (node (lf 16712016057) (lf 8191246172719034187814) (lf 16712016057) (lf 16712016057))) (node (node (lf 1319065) (lf 1080990363466727526) (lf 1319065) (lf 1319065)) (node (lf 1450145) (lf 1022408384407977998) (lf 1450145) (lf 1450145)) (node (lf 134705812644037) (lf 8560009904213916385294) (lf 134705812644037) (lf 134705812644037)) (lf 3277089))) (node (node (node (lf 303109) (lf 3375461) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 131953073193006) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 792721501991600160) (lf 44535523106831) (lf 44535523106831)) (node (lf 893029) (lf 972859988790181910) (lf 893029) (lf 893029))) (node (node (lf 3154239499) (lf 11543814188) (lf 3154239499) (lf 3154239499)) (node (lf 11879702701) (lf 1117012562409111606) (lf 11879702701) (lf 11879702701)) (node (lf 12691900403601495359512) (lf 1022431476971077688) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056371) (lf 8560118000500578123808) (lf 2056371) (lf 2056371))) (node (node (lf 5973155865) (lf 1105998) (lf 5973155865) (lf 5973155865)) (node (lf 16711622837) (lf 126459138850916) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621479638) (lf 8191075021639542636556) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1720444884563509310) (lf 8191291214212866113584) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88253503491431971867082756) (lf 98967589650476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026930679425286276) (lf 1022399588717477908) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608413863) (lf 7969849201842958352398) (lf 128108608413863) (lf 128108608413863)) (lf 3178801))) (node (node (node (lf 139271) (lf 3359083) (lf 139271) (lf 139271)) (node (lf 130304007577765) (lf 8043618184630142189620) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948553) (lf 1022439171941974048) (lf 16174948553) (lf 16174948553)) (node (lf 7449927727) (lf 828750296124751898) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 11678031918) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 123157785346106) (lf 12148170915) (lf 12148170915)) (node (lf 52233044189211) (lf 138002668585020) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523817079) (lf 8191291205416773091360) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832378005) (lf 15033491552) (lf 14832378005) (lf 14832378005)) (node (lf 137451705688234) (lf 9371954915616207143002) (lf 137451705688234) (lf 137451705688234)) (node (lf 12986944728738600517664) (lf 5903633721598635327502) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162371) (lf 972886377069330492) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 9150422824656682041388) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899528773) (lf 1130525562193559572) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642313) (lf 8191075026037589147668) (lf 66528037642313) (lf 66528037642313)) (lf 3277113))) (node (node (node (lf 1187973) (lf 3408249) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122137102) (lf 8265123228703135580212) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 1130525563267301412) (lf 1761367) (lf 1761367)) (node (lf 16175194321) (lf 999895880608120858) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013707411) (lf 12080701492) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 15301640270) (lf 134702591025317) (lf 134702591025317)) (node (lf 191321466445914) (lf 1044959920871243838) (lf 191321466445914) (lf 191321466445914)) (node (lf 66527500640313) (lf 8191327236412815376420) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375612431) (lf 1117010364392734806) (lf 6375612431) (lf 6375612431)) (node (lf 8523341879) (lf 124803965485068) (lf 8523341879) (lf 8523341879)) (node (lf 15101206689) (lf 828740400520052750) (lf 15101206689) (lf 15101206689)) (node (lf 3244301) (lf 8560289153779092930622) (lf 3244301) (lf 3244301))) (node (node (lf 3825541159) (lf 9371927868729675431980) (lf 3825541159) (lf 3825541159)) (node (lf 15638012101) (lf 1130517865746268182) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579047833768) (lf 999881586956779542) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 9371783754641110941742) (lf 3154485291) (lf 3154485291)) (node (lf 15906513037) (lf 138002668584986) (lf 15906513037) (lf 15906513037)) (node (lf 1958091) (lf 7010555464011580047382) (lf 1958091) (lf 1958091))) (node (node (lf 1155085) (lf 9060335621) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 119852807864374) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061571270) (lf 1022425978875985968) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 679987) (lf 8560036935707285307424) (lf 679987) (lf 679987))) (node (node (lf 117657945956486) (lf 136348368306230) (lf 117657945956486) (lf 117657945956486)) (node (lf 31339772813337) (lf 139652339056726) (lf 31339772813337) (lf 31339772813337)) (node (lf 6376087631) (lf 1022438076188426328) (lf 6376087631) (lf 6376087631)) (node (lf 2089211) (lf 855780690384879664) (lf 2089211) (lf 2089211))) (node (node (lf 1843361) (lf 1144046255204073479) (lf 1843361) (lf 1843361)) (node (lf 5033730115) (lf 124804099702798) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229092) (lf 8191102044336818536462) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260709))) (node (node (node (lf 1351813) (lf 3539301) (lf 1351813) (lf 1351813)) (node (lf 33538393350181) (lf 9150566940944269787182) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929432590) (lf 124805307662368) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974509) (lf 7969849206241004863510) (lf 1974509) (lf 1974509))) (node (node (lf 95667176464518) (lf 1026915279751708679) (lf 95667176464518) (lf 95667176464518)) (node (lf 16174686383) (lf 1144039658134208566) (lf 16174686383) (lf 16174686383)) (node (lf 136903762043081) (lf 1022439173552586808) (lf 136903762043081) (lf 136903762043081)) (node (lf 9224480056518695862450) (lf 990879885126238240) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877015) (lf 126452897726542) (lf 14563877015) (lf 14563877015)) (node (lf 16711622809) (lf 131956831289446) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 8191102043237306908684) (lf 1843297) (lf 1843297)) (node (lf 17114718431) (lf 8117423177522647384120) (lf 17114718431) (lf 17114718431))) (node (node (lf 99517413499043) (lf 8412526040109193527340) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687948871) (lf 1022407285298987028) (lf 56630687948871) (lf 56630687948871)) (node (lf 8781695141208057757862) (lf 8191246159524894654478) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309873))) (node (node (node (lf 598021) (lf 3285391) (lf 598021) (lf 598021)) (node (lf 8707655931444491223180) (lf 9371783757939645825076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353737) (lf 1022408385884373028) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 972865486348091418) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940559) (lf 1035923580733145134) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 136351925076026) (lf 1482805) (lf 1482805)) (node (lf 12765570287955625000986) (lf 124809334456380) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 8523800679) (lf 8560289137286418513952) (lf 8523800679) (lf 8523800679))) (node (node (lf 14765260948) (lf 16107044869) (lf 14765260948) (lf 14765260948)) (node (lf 4094124077) (lf 9372063008604333998182) (lf 4094124077) (lf 4094124077)) (node (lf 123710025179297) (lf 675618013457858574) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293443) (lf 990910671452045372) (lf 3293443) (lf 3293443))) (node (node (lf 88859811084653856798556166) (lf 1026915279751987244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 1022407285433204758) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404901) (lf 7010591491709087449108) (lf 132506789404901) (lf 132506789404901)) (lf 3440955))) (node (node (node (lf 1253521) (lf 3187075) (lf 1253521) (lf 1253521)) (node (lf 97318524510351) (lf 8486529193584326639668) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106488855) (lf 91266109374502) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175177905) (lf 114354578489370) (lf 16175177905) (lf 16175177905))) (node (node (lf 945853788350218387) (lf 1026919680147488820) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1098979476296319140) (lf 981902372551442510) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1843421) (lf 1022438074846249028) (lf 1843421) (lf 1843421)) (node (lf 16712130777) (lf 8191147093527231856678) (lf 16712130777) (lf 16712130777))) (node (node (lf 6375563287) (lf 1117012563415990362) (lf 6375563287) (lf 6375563287)) (node (lf 17114325167) (lf 1022431474018287628) (lf 17114325167) (lf 17114325167)) (node (lf 811075) (lf 990869989521309710) (lf 811075) (lf 811075)) (node (lf 3178773) (lf 8560289158177139441734) (lf 3178773) (lf 3178773))) (node (node (lf 7046766629) (lf 9371981911925203976236) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 1130525562327777302) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 720658407778156566) (lf 893003) (lf 893003)) (lf 3227975)))) (node (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 3959775243) (lf 1035923578652573742) (lf 3959775243) (lf 3959775243)) (node (lf 1062970472298791108) (lf 138003473989658) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 2056395) (lf 828744798835245078) (lf 2056395) (lf 2056395))) (node (node (lf 11610988683) (lf 131950455947269) (lf 11610988683) (lf 11610988683)) (node (lf 62125695688749) (lf 14630469686) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061472918) (lf 1130525564072607792) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007267) (lf 7674638256163890004000) (lf 2007267) (lf 2007267))) (node (node (lf 2214797335) (lf 12483338298) (lf 2214797335) (lf 2214797335)) (node (lf 66524279119913) (lf 131956025983066) (lf 66524279119913) (lf 66524279119913)) (node (lf 8523604055) (lf 1130525567025397852) (lf 8523604055) (lf 8523604055)) (node (lf 208914994790492) (lf 972874282441343024) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 11476967587) (lf 6862972516317008347180) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 1022431474152505358) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 8191147080333092323342) (lf 1892455) (lf 1892455)) (lf 3260711))) (node (node (node (lf 188423) (lf 3457383) (lf 188423) (lf 188423)) (node (lf 33538124849165) (lf 9372026949020989390894) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434569) (lf 1130511269347491872) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941677) (lf 8191237156723686408214) (lf 1941677) (lf 1941677))) (node (node (lf 2214731791) (lf 1116987274514333740) (lf 2214731791) (lf 2214731791)) (node (lf 16174686377) (lf 1144050653250650166) (lf 16174686377) (lf 16174686377)) (node (lf 1117015867454570696) (lf 124807320944700) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121131061) (lf 7969849211738563002400) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416458905) (lf 136347495546887) (lf 12416458905) (lf 12416458905)) (node (lf 11584834534455804051498) (lf 139654083887216) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332690018385) (lf 8191147079233580695564) (lf 53332690018385) (lf 53332690018385)) (node (lf 2089209) (lf 8191327247407931654200) (lf 2089209) (lf 2089209))) (node (node (lf 125906229469349) (lf 11543167020) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768226848774) (lf 81370504724500) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243941) (lf 8191345238716696985614) (lf 62129454243941) (lf 62129454243941)) (lf 3473717))) (node (node (node (lf 335897) (lf 3457393) (lf 335897) (lf 335897)) (node (lf 1433647) (lf 119858847760436) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 124805576097828) (lf 6107619411) (lf 6107619411)) (node (lf 17114718383) (lf 999889283538255898) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879587985) (lf 1144009971319816197) (lf 11879587985) (lf 11879587985)) (node (lf 33538661720085) (lf 9371927876426256826426) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610379350227) (lf 127550328954940) (lf 122610379350227) (lf 122610379350227)) (node (lf 7986798647) (lf 8191147092427720228900) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813719) (lf 16644087928) (lf 2214813719) (lf 2214813719)) (node (lf 34638576148527) (lf 1022399588180606988) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890961617) (lf 7674521152677973508110) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178761) (lf 8191237178713918963774) (lf 3178761) (lf 3178761))) (node (node (lf 783718705347707014) (lf 119858310889516) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047094345) (lf 82470016352278) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915945) (lf 720658405899059222) (lf 136904835915945) (lf 136904835915945)) (lf 3244349))) (node (node (node (lf 1646745) (lf 3416479) (lf 1646745) (lf 1646745)) (node (lf 105015240155279) (lf 8855473082258443518004) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441748167) (lf 1022425978204897318) (lf 119311441748167) (lf 119311441748167)) (node (lf 132506789224625) (lf 990896377800671258) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182836929063844724740) (lf 1144013270325116980) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098979476296204436) (lf 1080983764853276750) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 69825498701915) (lf 1022431477910601798) (lf 69825498701915) (lf 69825498701915)) (node (lf 136905775325369) (lf 8560118003799113007142) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 4228046863) (lf 1035953267547095140) (lf 4228046863) (lf 4228046863)) (node (lf 12819308705) (lf 1044959917515800588) (lf 12819308705) (lf 12819308705)) (node (lf 1859779) (lf 6789122473134578204686) (lf 1859779) (lf 1859779)) (node (lf 3293461) (lf 8560289163674697580624) (lf 3293461) (lf 3293461))) (node (node (lf 11342766245) (lf 98967723868206) (lf 11342766245) (lf 11342766245)) (node (lf 1794251) (lf 124805710135322) (lf 1794251) (lf 1794251)) (node (lf 909355) (lf 7969714098252183502870) (lf 909355) (lf 909355)) (lf 3162443))))) (node (node (node (node (node (lf 548871) (lf 3342673) (lf 548871) (lf 548871)) (node (lf 12416524453) (lf 837765192095285294) (lf 12416524453) (lf 12416524453)) (node (lf 14832771275) (lf 15234203674) (lf 14832771275) (lf 14832771275)) (node (lf 1958125) (lf 747680005542428694) (lf 1958125) (lf 1958125))) (node (node (lf 1812045835) (lf 3359103) (lf 1812045835) (lf 1812045835)) (node (lf 105015105872015) (lf 12482723894) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441649815) (lf 1044959919260631078) (lf 119311441649815) (lf 119311441649815)) (node (lf 958547) (lf 999917870841004058) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 1089590) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1117019159478976590) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701903) (lf 1044959921408114758) (lf 69825498701903) (lf 69825498701903)) (node (lf 136905641238713) (lf 8117423167627042734118) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1318945) (lf 1144039658604183652) (lf 1318945) (lf 1318945)) (node (lf 12416589985) (lf 1022405085873045518) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076773038304280612) (lf 7969714093854136991758) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490079))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 119858445107246) (lf 11745452195) (lf 11745452195)) (node (lf 1062970472298741900) (lf 1130493677161185312) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7584194661) (lf 855766396733718550) (lf 7584194661) (lf 7584194661))) (node (node (lf 1417357) (lf 837764097616855084) (lf 1417357) (lf 1417357)) (node (lf 11215841098488869093392) (lf 16643981366) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882121) (lf 1130507972423172152) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023635) (lf 7674674284960909033504) (lf 2023635) (lf 2023635))) (node (node (lf 5972893717) (lf 1080966174210916410) (lf 5972893717) (lf 5972893717)) (node (lf 11511308765289616048152) (lf 131956428636256) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140202699612375) (lf 8191029985643268849676) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089087) (lf 8191210149419573297200) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 810742494550982700) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459221259681832964) (lf 1022439170734014478) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 131407277777095) (lf 972855590743670798) (lf 131407277777095) (lf 131407277777095)) (lf 3359023))) (node (node (node (lf 1368199) (lf 3260777) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 837768491972378676) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716465226540187664) (lf 1022435873407041568) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584210991) (lf 8191345243114743496726) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957261) (lf 837765197128482862) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 1144016568389845050) (lf 3959857203) (lf 3959857203)) (node (lf 1117015867454455960) (lf 124807857881148) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712114357) (lf 8191246169420499304480) (lf 16712114357) (lf 16712114357))) (node (node (lf 6107389979) (lf 14630838362) (lf 6107389979) (lf 6107389979)) (node (lf 105015911276715) (lf 8486529212276024311894) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332555735073) (lf 8191327223218675843084) (lf 53332555735073) (lf 53332555735073)) (node (lf 2040033) (lf 999903577189630012) (lf 2040033) (lf 2040033))) (node (node (lf 8412526040113556504708) (lf 8043618180232095678508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789254) (lf 1022431474555158548) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500755017) (lf 8191029990041315360788) (lf 66527500755017) (lf 66527500755017)) (lf 3178809))) (node (node (node (lf 1253511) (lf 3506547) (lf 1253511) (lf 1253511)) (node (lf 34637770711055) (lf 139650057355316) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 1022435873675477028) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510795824) (lf 855780690384781338) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812111379) (lf 98965106638900) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740197) (lf 14362001486) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126021967331868874) (lf 1022435875420307518) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17114783959) (lf 999889283538452516) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228128791) (lf 1008923973335646294) (lf 4228128791) (lf 4228128791)) (node (lf 8523341883) (lf 1022413881831981068) (lf 8523341883) (lf 8523341883)) (node (lf 15101272273) (lf 720654007852548110) (lf 15101272273) (lf 15101272273)) (node (lf 3326217) (lf 8117540274411494113342) (lf 3326217) (lf 3326217))) (node (node (lf 1384489) (lf 136350985551916) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 1022424877619511318) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063144) (lf 936831191234068502) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195205)))) (node (node (node (node (lf 548899) (lf 3277145) (lf 548899) (lf 548899)) (node (lf 15637881001) (lf 1116988373153005614) (lf 15637881001) (lf 15637881001)) (node (lf 15906513093) (lf 124807857881114) (lf 15906513093) (lf 15906513093)) (node (lf 1941675) (lf 8560036930209727168534) (lf 1941675) (lf 1941675))) (node (node (lf 11476787339) (lf 3473791) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 1116994970222805046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976533143) (lf 138000520937520) (lf 122609976533143) (lf 122609976533143)) (node (lf 974899) (lf 8560027928508030550048) (lf 974899) (lf 974899))) (node (node (lf 118207768879251) (lf 126452897726518) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 125358687682646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825364451415) (lf 1022439175163199568) (lf 69825364451415) (lf 69825364451415)) (node (lf 16711884985) (lf 8191291208715307974694) (lf 16711884985) (lf 16711884985))) (node (node (lf 15100813465) (lf 1117019160485757030) (lf 15100813465) (lf 15100813465)) (node (lf 104465954111648) (lf 1022413881966198798) (lf 104465954111648) (lf 104465954111648)) (node (lf 134705812644005) (lf 747675607495917582) (lf 134705812644005) (lf 134705812644005)) (lf 3178789))) (node (node (node (lf 565253) (lf 3391845) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 136351119769646) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 1022413883174158368) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693613) (lf 999881586957058070) (lf 7315693613) (lf 7315693613))) (node (node (lf 5301985295) (lf 11543085063) (lf 5301985295) (lf 5301985295)) (node (lf 132503030849709) (lf 1144034160575987766) (lf 132503030849709) (lf 132503030849709)) (node (lf 103972048137830297584074776) (lf 1130517868027969592) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859795) (lf 855771894291857440) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 117656804573262) (lf 10268893333) (lf 10268893333)) (node (lf 136901614280873) (lf 131956697071716) (lf 136901614280873) (lf 136901614280873)) (node (lf 139653010940122) (lf 8560009903114404757516) (lf 139653010940122) (lf 139653010940122)) (node (lf 1720444884026638398) (lf 8191327243009885143088) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 88255274378863047984037892) (lf 7896017206044386557996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 124804502077460) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 8117423154432903200782) (lf 131407143297191) (lf 131407143297191)) (lf 3211569))) (node (node (node (lf 204807) (lf 3391851) (lf 204807) (lf 204807)) (node (lf 130304007577741) (lf 8264979113515059462196) (lf 130304007577741) (lf 130304007577741)) (node (lf 16175079633) (lf 1130525562998865952) (lf 16175079633) (lf 16175079633)) (node (lf 8523735119) (lf 87964957016090) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731956877) (lf 11678048302) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 125356808634426) (lf 12148170899) (lf 12148170899)) (node (lf 51133398212635) (lf 118753900298300) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147495) (lf 8117540257918819696672) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832377997) (lf 15301910628) (lf 14832377997) (lf 14832377997)) (node (lf 137451504287914) (lf 9372063002007264231514) (lf 137451504287914) (lf 137451504287914)) (node (lf 12986944728738600452128) (lf 6124994650483552600078) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195139) (lf 999907975236206652) (lf 3195139) (lf 3195139))) (node (node (lf 30239724199971) (lf 9371783753541599313964) (lf 30239724199971) (lf 30239724199971)) (node (lf 5436416071) (lf 1044959918052671508) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642281) (lf 6789149498030877360148) (lf 66528037642281) (lf 66528037642281)) (lf 3309881))) (node (node (node (lf 1253509) (lf 3424633) (lf 1253509) (lf 1253509)) (node (lf 91277957943849737030778894) (lf 9371927873127721943092) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106587207) (lf 1044959919126413348) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507191877809) (lf 855785088431357978) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161191059) (lf 1008905279020367879) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 16107044942) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101305051) (lf 1022425980218163268) (lf 15101305051) (lf 15101305051)) (node (lf 13872496543863466164312) (lf 6789194543922755797030) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375858209) (lf 1008926172358901850) (lf 6375858209) (lf 6375858209)) (node (lf 8523341871) (lf 1022421578413490188) (lf 8523341871) (lf 8523341871)) (node (lf 8302034753247350751392) (lf 855761998686928910) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260685) (lf 8191291226307494019142) (lf 3260685) (lf 3260685))) (node (node (lf 7046766631) (lf 8855464070661142249516) (lf 7046766631) (lf 7046766631)) (node (lf 14564335817) (lf 1022435872735952918) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052578913616040) (lf 1044917583901573142) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 3959791659) (lf 11677581358) (lf 3959791659) (lf 3959791659)) (node (lf 15906611397) (lf 124809065988122) (lf 15906611397) (lf 15906611397)) (node (lf 1958059) (lf 7674638250666331865110) (lf 1958059) (lf 1958059))) (node (node (lf 9887652990688889487364) (lf 1105925) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 136347495546934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 1022431476434206768) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13651122103079349665842) (lf 6789194540624220913696) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117657878806662) (lf 136348502523958) (lf 117657878806662) (lf 117657878806662)) (node (lf 66524279136309) (lf 123159932829786) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523604059) (lf 1022439175700070488) (lf 8523604059) (lf 8523604059)) (node (lf 2056411) (lf 882802288551755824) (lf 2056411) (lf 2056411))) (node (node (lf 1335331) (lf 1144050653854679160) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1022421578547707918) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 792711603769704462) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309861))) (node (node (node (lf 1613957) (lf 3359079) (lf 1613957) (lf 1613957)) (node (lf 26941055082509) (lf 9371927869829187059758) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644899552838074382) (lf 137999447195680) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177901) (lf 8117423158830949711894) (lf 16175177901) (lf 16175177901))) (node (node (lf 95667109314694) (lf 1035922479140667399) (lf 95667109314694) (lf 95667109314694)) (node (lf 11879686313) (lf 1117019159478976566) (lf 11879686313) (lf 11879686313)) (node (lf 136903762043033) (lf 1130525564609478712) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007157) (lf 999887084515196960) (lf 2007157) (lf 2007157))) (node (node (lf 10805780629) (lf 131950321729614) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424494424216) (lf 136354877866086) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332690051161) (lf 792710504258076684) (lf 53332690051161) (lf 53332690051161)) (node (lf 17114587327) (lf 8191210153817619808312) (lf 17114587327) (lf 17114587327))) (node (node (lf 125906229436579) (lf 8486313016404165951532) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 1022408384810631188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 7969930266636251168782) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326257))) (node (node (node (lf 204817) (lf 3375473) (lf 204817) (lf 204817)) (node (lf 1062946280693907596) (lf 12080234548) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353681) (lf 1022413883442593828) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194287) (lf 990879885126008858) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 1080959577141149742) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286629) (lf 139650460008506) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765570287955624935450) (lf 122052435230780) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 8523800663) (lf 6789194542823244169252) (lf 8523800663) (lf 8523800663))) (node (node (lf 14765260940) (lf 16107217008) (lf 14765260940) (lf 14765260940)) (node (lf 4094074925) (lf 16845135932) (lf 4094074925) (lf 4094074925)) (node (lf 15101321425) (lf 7010438366023221690382) (lf 15101321425) (lf 15101321425)) (node (lf 3416479) (lf 999917870841004092) (lf 3416479) (lf 3416479))) (node (node (lf 88859811120682653817520134) (lf 1035922479140945964) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286981) (lf 1022408384944848918) (lf 5973286981) (lf 5973286981)) (node (lf 136904835916005) (lf 8191210134026410508308) (lf 136904835916005) (lf 136904835916005)) (lf 3473723))) (node (node (node (lf 1384593) (lf 3219847) (lf 1384593) (lf 1384593)) (node (lf 105015240155303) (lf 8855464075059188760628) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232641372183) (lf 124805710315558) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057660081) (lf 122052099407898) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220629) (lf 1035926877187244039) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 1008923970718318670) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1826911) (lf 1022439174357893188) (lf 1826911) (lf 1826911)) (node (lf 16712130745) (lf 8560081975002093977638) (lf 16712130745) (lf 16712130745))) (node (node (lf 4228079631) (lf 1026943867054456839) (lf 4228079631) (lf 4228079631)) (node (lf 140200551866543) (lf 1022435872064864268) (lf 140200551866543) (lf 140200551866543)) (node (lf 811043) (lf 999877188910268430) (lf 811043) (lf 811043)) (node (lf 3195157) (lf 8117540284307098763344) (lf 3195157) (lf 3195157))) (node (node (lf 3825606697) (lf 810743594062610478) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 1044959918186889238) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 7010483406417541988374) (lf 892971) (lf 892971)) (lf 3260743)))) (node (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 1080959575597367342) (lf 11745468587) (lf 11745468587)) (node (lf 990906280788394124) (lf 124809468690458) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 2056363) (lf 7010591492808599076886) (lf 2056363) (lf 2056363))) (node (node (lf 1155211) (lf 810742499852582956) (lf 1155211) (lf 1155211)) (node (lf 62125695688745) (lf 15033172022) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798001593970114710) (lf 1044959919931719728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 7969786161343779700768) (lf 2007251) (lf 2007251))) (node (node (lf 3825410071) (lf 12483354682) (lf 3825410071) (lf 3825410071)) (node (lf 66524279119897) (lf 136354072559706) (lf 66524279119897) (lf 66524279119897)) (node (lf 8523604047) (lf 1044959922884509788) (lf 8523604047) (lf 8523604047)) (node (lf 208914994790460) (lf 990888681219260464) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 11476983971) (lf 95669054717996) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 972855591482097678) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 7010591488410552565774) (lf 57731273252903) (lf 57731273252903)) (lf 3309863))) (node (node (node (lf 319495) (lf 3539303) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651620) (lf 9372062977818008420398) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192783) (lf 1022425977802244128) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 8191246163922941165590) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 1116987274648551468) (lf 3288473615) (lf 3288473615)) (node (lf 16174686353) (lf 12482887738) (lf 16174686353) (lf 16174686353)) (node (lf 1008925627905540248) (lf 138001460478012) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 958565) (lf 8117423164328507850784) (lf 958565) (lf 958565))) (node (node (lf 14563942553) (lf 136348502523982) (lf 14563942553) (lf 14563942553)) (node (lf 11584834534455804051482) (lf 139654620758136) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332690018337) (lf 855760899175579660) (lf 53332690018337) (lf 53332690018337)) (node (lf 2089201) (lf 8560289150480558047288) (lf 2089201) (lf 2089201))) (node (node (lf 125906229502117) (lf 1144008871808253996) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044291) (lf 124804502355988) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 8560289127390813863950) (lf 66527500755045) (lf 66527500755045)) (lf 3408183))) (node (node (node (lf 598041) (lf 3482023) (lf 598041) (lf 598041)) (node (lf 26941189349391) (lf 123157382692916) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107586627) (lf 1022421580024102948) (lf 6107586627) (lf 6107586627)) (node (lf 1974385) (lf 792724797103849498) (lf 1974385) (lf 1974385))) (node (node (lf 14027071633) (lf 1144009971790233646) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 9371954898024021098554) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956933029675210) (lf 127558583386172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986667575) (lf 8560081973902582349860) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214813711) (lf 16644104312) (lf 2214813711) (lf 2214813711)) (node (lf 4228341815) (lf 124803965206540) (lf 4228341815) (lf 4228341815)) (node (lf 15101305049) (lf 7969669057857863204878) (lf 15101305049) (lf 15101305049)) (node (lf 3211529) (lf 8191246185913173721150) (lf 3211529) (lf 3211529))) (node (node (lf 8486285992611741450374) (lf 123156845821996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159881) (lf 124804636573718) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803301) (lf 792716001010728982) (lf 136905372803301) (lf 136905372803301)) (lf 3309885))) (node (node (node (lf 1646761) (lf 3441021) (lf 1646761) (lf 1646761)) (node (lf 131404458762415) (lf 9150620987438333214772) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311441748119) (lf 1022431475763118118) (lf 119311441748119) (lf 119311441748119)) (node (lf 16174948529) (lf 999903577189629978) (lf 16174948529) (lf 16174948529))) (node (node (lf 1243022086067363844) (lf 1144013269854748679) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 31339772796951) (lf 1117012562409111630) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510338139) (lf 1022435875957178438) (lf 6510338139) (lf 6510338139)) (node (lf 16712114409) (lf 855775192826740774) (lf 16712114409) (lf 16712114409))) (node (node (lf 6375530511) (lf 1035953265466703879) (lf 6375530511) (lf 6375530511)) (node (lf 1564857) (lf 1022398488803180558) (lf 1564857) (lf 1564857)) (node (lf 1859747) (lf 720654009731645454) (lf 1859747) (lf 1859747)) (node (lf 3326229) (lf 8191345279398627213400) (lf 3326229) (lf 3326229))) (node (node (lf 11879653543) (lf 8043591159733843034158) (lf 11879653543) (lf 11879653543)) (node (lf 1663115) (lf 124806381305882) (lf 1663115) (lf 1663115)) (node (lf 811083) (lf 8117288050842128351254) (lf 811083) (lf 811083)) (lf 3440975))))))
set_option maxRecDepth 524288 in
private def p29379 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40260188037089e109a7cfc2191f3d17662ec86e10bbd1f4638f90090fa1200642f8800a187143c39450c188fa1ad285fc21906ba0cf285ec2bb04b542ee0198035216942e601980351f6942de16f88339066217c3de50b5865a0bca859c7a90fad3f167e28696a16306ac62e50af83d2321a84cd09900c542b603190990135177e32a85b28b2715e436285df0b2542ae42f88328b4319242d0476190d21d8403149899312018a854c83110e221fa853c133010109de13b81de8f0321d43c044bb897602027eec7170e2a3f72431c87d10c61a5a852c4eb2079248e491835311f11d8e3b18062a147427407d90a190161dde43b87769fbb14a4850476b8ed63f7415550a1968234124e4c3531391427e4dc8353139d42761eb84b0a137018c04b9099a1221d7a406c80d10d22d0e3c5818a96831c545a084f9968613e427d84fd15f12d0e5a18b050a1a2d125a1c50f0a262bda5a0c7170e2a2d0c5a6851995f614645a04b438e2e1c5457a8501968614045804af58a06141c57a4ff79fee1daa22bc45701011f0643887c090cb21c44328696a12f21a44065095907a1f5a849c61d0845424643b876aa11f0c147ff508d827e0374040489f86aa0d4c44f508b81be0202844c4eb16311d8e3b180fb10aa1dea7fdc0631ff6203a4c4c9890ec1421e406898990d220123c9c8690f25261e4c38989010142160a08080a1070afc15e8080a1030abc32b8292a0d31c5c27184e10c2a41a283fd06109ca188c2358469044a0884013507d85a60b441fd505f8592051c7d684d50fb71f6c3f1881ea04b1b7c82f480990e22022426c6050cc64094426507b9056200a83cc0e1010141de3f187daa0eb0ab4147483d90be20f2839c3612021221e164835f06791f4644387d10e561a3e347833ca0e3197c3a5506f867e41b67df8878a0d7199414c828ea0d31a9c39c5067828e13fc26b506590fa209a80cc5732031418e36a86490e51418630c86af09c9417e085830ea0bb0ed42d05031898240c282dc09f01253e061f68080869f1c647c0834f1f060b4416990348f0b21d43c250599ff6018a7c0c7190c4208b41178f80a0af1e2c3e5c8690f95204640887cf90461f3a82ac5ad0bd5414e321872890a7214c30250518cae0a3a819c7190d660b44169903309cd1d5e3ab887a869b1c6411483710699413e114862286931c6411483770cba0d2435487389f3318f47cc504d84463e6240ac889102940c626b84d50bf640c2414c64f0e5d205e0858e388eb71b6439644c1910e222c3ad875710f2205c26047598eb220a27fec0631ffa0c9a260c4d709aa17d4343871c897b1c641a6449d897a01f42604497893a1a9c24b504b8ca21b641b5872aa0931c7480f90478daa192439545a58ae61692822c20303fa1652821c57b0afe077a820c75b109a181240ec759103940fe38c834ea07b144c81d871d10f21d6c40a88871f6140ee28983f70c9e1a0c343872920733edc269503790fa205a81ac4032067100401343fb87fe0fec0134fb79f6e205a809c63d202520ee41d888ca0631a34394502f8afa15fc013502d8dae1464394502b8cca40a643d887d10b1409e7c388568f4f18ac80e86650f4e409644488569fcb18f47f250238c861caa810c6390c45407e8048886907721c441d501d842a0a74134501b8c2e181c129484f909e181280cc3b50b49405e398900504d1405615d8252a027029c12c501185920cf212fc5f70c06199c12f8432a01f08641648344a01b04d4088500b902a402644488788f53217c3d4500784320d941378731200b1ea442f888ea00703ac0825001808e077432d8fce9fff0c940318ffd8f9a3fee42a87629ff30e5c1e142fd806a07f40cd81c485e70bcc35082fc9fef21dc3c440ef88c61382076c0ef01da1ad27fac2cb06913fce35486b309293fc6019813901013f6e2d683e71fb53fbe2bd85af0c453fb60cd81c29fd70bdc17986c70d9208242f54fe983fe07f412943c987920f1c7f3c3e107c610727f2c7190446188a7edc0471fb53f8e023820101013f860fb83209fbf087c31e83fd0c453f7643b87ae9fb7078401283c49fb30f8c22c4fd780920f9c0404fd582960bea7e9c3f10e1a19e42f6479190ee1e427e6c0471f993f3e0fe8fce9fa30df41c38f149f9f011c0cd81e09f9709dc7e54fcd83c200540404fcb808e07fc0f147f190ea1fc2225c44b01010cd63e887d90eb61d6443c881d09aa135c34385f50e490cce199833501013f2636c836d0e613f1e1f880809f8b219443887d49f8701d425f4fc18dc612d424a4fbf91121f427dec2c90db20d147ddcfa10e553ee67d5854a9f6f1d5c44545e78bce139a7c8c7191f213e762b886c30c5e3e727dac2cb05f53ece2bc85929f371c5c7cd4fb18c9e0fdc394868d09a53ebe19682f69f5b051c1a24fab9f0e20927d4c3a9004d3e9e360863106ae1c7a7d2c88b1f471cb439786830be21c7a7d0c88b0fa721f43e94f9f858e0cf27cec1ab0b113e6e1fe84e49f33029c12b4f978e320d227cac815102e1d6c3ab887911163e4e38e85f10e513e46111834c9f1f051c10c84d50d2a0d127c6c6eb0e953e2e32882150e563e26302888b109f21f44274341828e0d027c3c889110d3e163ac88909f071394359834e9f0313942f3c46908d6009a1e4c39b079117962f2807f0bcd) (ReplayFast.packedGroup 6 0x51c1a287db20cd456e1148ff4868313a41a05159821638d21a0c73706822c728a7c21706aa221a8a1c0af0ca609aa1a0caa5229e0d7c8a18341145a45544f24697828e0b2434b5155814e18f410f82ad04ad453e8a79154a2af05740b08e34a2ab2b4c1a68a2c8fbb1f743bc80fca2a7045c078834aa29f453c56951518d722cea8a7caa506d2097457780af1f2212f41a589e5045e0b2c05b8a6306ae368a8a6cb35154a0da412e81d1229a02bc577514d897a08b411781e5016e36428a5c2c92049452603f807b098d450e8a18b26a28f06440405145858a294a34bc86f09aa180434b5143828e44fa7d7c6c71f5d45063108256a27f21143ec881d226f44dc577513d88ba2c4289dc3f7015e194c219433f866a0cfa89cc135022944de1fb9066a26b08040f1513387063e5a898c22d1f2d44be16582f6a1c7438c39c512d87061ce2894c567225244ae72281651b7544a62b685671da1449e0988110a24b0dd439c51238eee1d72890c1bf0c76166a88fc075098d447631c83aca2370ff4886511987fa13cc27249899312111a88bc88b0eae1c7288ac62d0d7e1c72889c08f016d44461118ff4a20b1b84882510f86e242b2886c63d014e108a7cacf9509a617d42fd871d203e1ca2885c827104a1d5c7c38f92a2133e1c26985fb0e5144162eb85b10b6e181c32d9045a08a44140ee5107a03e1c7a882c19b0b29440e1cb83c0a0df41bc38f51018222006c05b50ff8406077287ec8830e3943ee1d087e100c543e643390f78dde43d641b886aa1e718e41d58fb2a1e30c4417a4697903a1a5a877c0eb022143b63ab886ca1d704cc08850e98282131a873c223207d438e30b84bca1a30a4c14a822703c11ed63af87b5055143160df82f4a17b1e641d050ad84523e5a83fc1fb03da214a159c10d0f021d4a158c2b30562020282fc0d5016941760af854ea03b1d642a5500f841a17a215cc3f709a50ade15c82b70101401e3af87b505553ef624b849508ce04427d8c4a30ddd3e3e10c8344848f15e47d985970d361b241028623048e07027c2c20d0bd93e0e06980b491130854424487d805242b243bc71720fd097e329825e90eb0d8c7c74341842e0d02438c04321c521be1af905e8f4f0a743d345e78e2e179a434c36921a1219e36d905c90c3194480343c980920f2242fc7191f0521762898fb090ab0d847de48538ae63e122d0c5730b41214631b90bc909718dc8624277808e09da423c647203921161ae900e8b0b15c42c241af805a06ba0d8c02d036106b601681ac874b00bc1d243a1805e0e821d1c02f0745025e0148096813300a404c409b8052026a086c03d021903f601580fc83ab00fc0ea41d7807e075a0e9c03f03a503fe01580fe874f00bc1d341d9807e076207dc02b01f50ee602083b8877701041dd43b780820eda1dec0410779168e2b985a2905f21f4417476591121d9241bc889106d004642a80108fd721543f5479d90aa1e723cac8550f291dbe42a876e9057215442347b390aa1eca3fbc8550fed1d4643487508feb21a442247e990d21fa23bcc8690ef11f8e43487f48f8b1f8c3e247a58fc61e923c3c82b0f0d212642f88529063217c42e482390e221ba3ddc8710f751fbe43888308fc31f843f748138fc2212a403c7e110251ff63f088068ff71f843fd47e7904621223efc8230fbd1ed641187b48f3f208c3cf479790461e5a3a7c8770e9d1e6643b87e687f321d41fc474d90ea1d323b3c8750f311a5e43386968ecb218434b460590a218121fcc7fd07f1018e3b380628ebf1d94031475d8ebe018a3a9c75d00c500463a980108eab1d5400847518ea200423a7c74f002143960d185888b0f15c42c345898ae2162286bc04921ad435602190d4a01b011480645df8af6177a826c63d2099402631a9008a103087c840500183fa4002822c5792089400e01990029ff301247fc502d8c9e40b2077c71701dd3fd638c8ff49fdb07f47f64fdb84063f6a7e9c20f1fa5077602381dc83bf011c0ef41e1808e07820f2c04703c90f1602483c4878701241e143c180920f021e3c049078d1ce638a873883c7011c0f141c3806a070a271c71709c5138638b84e089cf1c5c27344df8e2e137a272c71709c90e762be839c816f010c05b45b98af616e2089c0450225045e0228116822b011408a40b5808602d2058c043016102ce02180b2820b00cc0824111808a04422cac5790b2916662bc85988b6f15ec2db45b58af616d22d9c57b0b6516c62bd85b0838300d40e041c9806a07220e2c0350389071e01a81c6875b00dc1d6434b8e320d2a2cbc5790b2d166e2bc859aa1b3010c86c45938c66164a830c71720c1410e023904286830d540a3833506811d363a68010a1c702c404790e18122188a07cc06301f21ddc3af50df8c3608bc11686b521bb11942338026a147049c01790a2a1b73bc478883051c253e1632485a29007193c21987311f0a200a86cc0d521a9435e1cd83c2a1ab024405950d38086011c14850d18ca2147c0578fc9200a09ba867c62f035608fa25dc049092d12e625c84baa19b3a346e682db1d55432e6d88f65085a3d7a72bce571bfe05c46c450c98ae6193436e90caa0cb0d94864487ba0ca21ea865c1d10b45432632887d09fff04947ff50c78d7e18b438f45d98af61762862c2bb044609523d1c85f0f45)) (q (ReplayFast.packedGroup 6 0x4a3e0708458a51b190c366872aa2ef1b248bb505587ce41527fdcffb09554a2e1e88393077612b43fb880ea5130bf493f863b1f6547c609a91f0a50f04d424383e509854a163f583a0a0ab080c82a5283872e0eb2249c7eb101d123624684930d694a0610081e0a00704bc801527f8336070293ec2671de144c61689130a4f716e487f85b0a4f3166c1048fb2a4ef18e41d4859aa48b18f412c4d418d764912381cd411dce08dc79046f7871e1bdc38186b4a4eb19fc1c7527389e60d3a337c6770cde188a277c3fd09de138a819c6b32065179e310822d045e179a938c6d90e5548e691c886aa4db1b5c22e926ca4df441c394526d89d63e52433c57310cd49ae0988112a0171c7480582b8a1db1c7487686eea0bb10fc1fb86450c5213ac38e888110f2220c40088150eb210cc82e84d6a4d3149c39c50f98c8a15cc2e290f8a4cf04cc08a5265906e21e2931c8811062198a930c075022140ce27384032065430e36b90c296871d845a1525f887216ec331525d8b921bba92dc88d10461bba92cc0c5054e025c84887aea4af1bc4411885aa4ab08240e45253842e0cf2928c5bb249f0a64332524d8336077241fc6430d9a172441f872aa4970e7c21250f1911e223485588230b0e1bc40d190f0a47748ec4475249837e18ec1295247905e21628e0d1c1111949162e48584a487198c2a186eea4833e1c395523f859e040417b523d82060ada91dc8310cc948e67c38728a46f1b041a9871ea46b409c39450e5873e4392919c463223145de31d9176a18b1c64862483fa04e198a3e2d0c903a220fc3e2830ea463277c27589dca45f03c407986f98e0a1be435a522d85b606b2915c0f301e21ad23f1c0c101321db43f1842d076d48a632d828ea43348643a9522781ca03f28c0c6070c2a1082213c5e9230217ba20dc4270c1a107a205c41b0816188a912c2d1045a40fa911c0fd24430c8490fc7cf0ef948161e6839301f648141d0521d8b3e075290dc13304020cda90cc76703a6097405852178052031c3a945a78b4e0f0a90ac5a9090a0f12909c0c3005200f407287628ce3183c31084228cd719c43358622901b203425552018e220fcc2f5859b0e22480431985eaa4231b242cd520f87260e82906c041007a38fa8fbc6590e711e3e8fb878ea417481407d520989e6446a903c9e70946276a8a2c63d228948163f0877ea40701fc03b8458a4031c442f6502b8c5240aa8ffc3d30ec147f6306862104a547ee20484150c4547e609380e508ea04328fbc76703a947d607280faa3e7082401080ed05e2163e2c781c4a3d316442f7477180be016c03081ad0f2e1df43b8800d81fa002404b400b80be016c005800d23d147c62438112a3df159c26351ed8f2647ae3b68096a3d3025c8cd80faa3cf16441d651e581ce03ea8f1c48f078147863bb80faa3bf1d9c3c751dd8f2e1df28edc3050332075a8ecc67908b1475e2c683aca3ab424404c51d3811a033c05951d18e563e867d0833ca39f095c12c91cd840a0712815d02b0e39472e17b82fb2393081c0e1516189d613f48b051c7833206c40eb85810b3a17aa7c0c0371f01471627a910ca3872c942758b1aa383208c3784f519eae3d442a08eb2a37f17c43954ccd99b614f466651bd83d607628ddc3db1a2546e667f8c810b3e346a8dbc45d164146d636a9047107616828d9c6a90d6612628d8c823111946be0cc81aca35b092c0e151ab979e0b7463750498d7e41228d4c037006210827d5c72f1f56153a1a0c4f30681469e3f187b0a34b074443451a3826204528d0c0d10169467e0b88d80a33b1eec170519b8ede1dea2fdcb1109462cea269c68d0bf6134a8ccc2c50615465e10a9142a32b1cbc39685f10d061c728c9c6cd08f1405e3289016a3230fcc2f7518f83561b0c2c3475b86da1d6a8c6c2c510c9462e1b7918a9f3f0d4c7cf518b8ca21cba8bfc36304323eb28bac3630432207c83b8faca29b087c1495145843e188a89fc147068544f60d582de93df18b431889eea20b06fc17d50c58596437c7fa502587ee194c21b4b4983a240921a0c34116391f6e36490c488f31c7480f872c868311e4552834106da1b6427487da901300d401982f28fb745fc8b0447986722a941a0836d0db21c9c274872d111a222c3e088090eae13d41a6874b22ea28b489e8b111f2a042c35b86890d7e0c3c23c8b2f03a20ebc8828b348d2f15ec37486b486931b247d94341967a2a9434b83410e7a1d04274834906be2b4a1a4d14522a22c9c56981470fb641bc1a98a6286830d041a48aa506820dcc5a49153145a0da440b8b1096930d041b986e7224a1ce432c914d14591a5e2748aa50e7a461489f8b4922a244f434b8ad2a27f46141a08aa50dce44fa8c4c08d004d44fe89284e9227d449632e9124a27f1d0489f5187814e06fc12d518586e645928c1c6310e3944fe5938ad3028e44fc51651818dc216e28adc37122b545fe0a38ad2a2fb193c7e4434189ea0d028a2c2c922892d2636f86d3169145ee0978110a2f30b2c81f4341868214ba8bbc1bf0b2945d64ab895b15a645ac53191739f4e27948b8cf9122df0e0c826516d907643228b5c7190dc61b1c1659169a1be40fa8b3c447210e12b28b2c2cb0695458e1af8ae2a2c3130439648898ca622228afc22f097945762dd85b28fb717d42fb835f0592) (ReplayFast.packedGroup 6 0x489c3bd90590b520bdc34f80f48b53004c05c8fd7004207141f38023191a323c19885eb0b520b9c23383c0a3e7031c78d4feb9ba6046c07185ab26bd1e0e1e685ab1e2d1bde05e93568b57008c8f343138042079c03086f71c264dc478881f303f63b647918feb07ce0fcc1f68f191e3a3c5c2d58dd326d20b5418981c50b021e0a2d5d3711e2207ec79181f31db207b477881e70042323464785aa9fd74dc478881fb1e4607cc76c81ed1de2079c0108c8d191e3fac2d5d1f30b5607827f5d3711e2207b477881e700423fac0f051f982e2365a3c1c39323f21e0c1d14feb80464dc478881f31db207ec79191e71e2e374c0f68ef10dee384c02e859d0b5a3c647f58f1d26d211d418e928a9fd73fac9bc537f9c2605747325379a6e23c440fd8f2303e63b6401081e7038a162c0e081ed1de21bdc709801926f2095c732815d1d324df609f931c9fd7008c9b88f1103e63b640fd8f2323ce3c5c6e981ed1de2017407182cf1fd616b49bdd2051e314de6010821f03b94dde37584ad895a478440553758b2217aa9b9c1691d314da602e92270ef61fac9b453718dee384c1c593711d31124e24984aaa6e3059c1bf8f14a6df16b40f0535980364d629b6c1691e414dae2d683e707854da6030920ea6cf0fb41d6533d8036059c0be933d1d314d9678d936387c60f029b0c1410e220fcc261533587ce0f0237bc0f101e6079c9b08f1102664cd419b838b191a323c1bf86f6a6c303ac6e9805d03ce038c010802303da07cc0fd8ef11db23c8c0f085ad1e32479c9afd2051e2d4d763f883bb26b711b408a533f866e1bf499cc70924554cd6099933501e6323464793391de207a476c82e70dd2045299cce6503ce00840ee933f1d324d3c0b093391b2d4cfe00d8fd126764cfc732535587163a6299ac1e700424cd479181ef26a54cd616a80eb1ba6018402e81e701c63234647933524561b2436393550bd54d669a793578166365a99ac2d501d6374c73280f103ce0064009869905ee04cc9ab8081266a064474c53358266058c99a84911e414d5e030805d01c64d561f383ed1e323c5c07e877b0fd6483a2c7c0f3004248ac173858ea6a7078477853519b2e4d3e0af8e64a69b0fac25f53478dda4d1a9a5c0c701314d260438098a68f0e2c7885345879e0eda9a1c20f01014d061c28f14a67f05dc6cb533d9b2e4cee06880b2a6730a1c78a5337a3a6365a99ac15d022a384a999c78903154cc60758112a65f08247eb532d87823c62995c3ef0ad213128ffc04123fd4a8606292a085db004c00c808085cf0bb417386b4801b424400652a1824a07dc11c82d9064a488c3e480092541487e90f80fea6530fbc993c481078143ee020839321f50bbe10785ea85d3041417482ef0d694c9609191e4a64700ac0c587890f161ddc3b0800301f520462588811064d479e1f691e6a4ff07f493f476380561d8a990c02b024e0f6c3b1531f8726167c1dc531d8062035c040531b8d721c7a98cc2750502188a98bc0e724094c563ba80faa627039c16d80fc94f307b453c531187ce16b486b51e987da47a2987c75f0f9e0c82986c3ad00460412985c0e72143049c07d90a10955122e24580f302254c260f9830306413f0e03c8fc2a60f07a40cc81b0a60b083c1038594a607116431a8424a603023c13a80b0a2070f848814fc781c23f1a97fc27903be007405852fd805e0f5c82c4839976e167c5e2482f8b0e20bc41c4fe99fd2078297dcb750a922dda673cce70a92338a97ccd1b0a7e3482976cc170a92304a652c61b25d92f966768b6f194a31e45f281fb0052030c094908ea5ef32b497ac54919614bce9678c5919460b745dd52f1817a2e72977c41325954bb612c91cd04ad4bae3308c42a5d32ecc0938c46a5cf171459652e5818e026a966c2d9024a03f253cc301064129de2bc857b14ea29e42e28a76a5974b2c67d83d51a2542be96690af18dd4b8e16e91ae8cf719ec2f252e18256048c5e452df8ef603ea96ec0cf25794b6e82c86ed0f9a0c9a96cc0c325af021c04b51cd8af215fc8e652d58276131a969c0cd017e2e72959c5790af61bb49594a83950629fa968c2dd14c14b3e9678bbf05ae2ed2967c2d905b63172665cccb0a923342966c1f503de3152965c3dd07b233c2962d2c50eb94b2606180cb16e94b1e3b0875d0eda00363bb800ca58b1ddc07f52c38d4a1abc24a8c43187e311c95b8c4ca5830bac95752bf9a26152468d52bd811a02c295dd2bb193e07ac64352bb83f207bc6384977807e25dc64352a387ca4a8a687cd0f188e313429e8c429a1f4aec684853f1a1d4aee2a485411a2d2f1e5e48549178d4ae65e284751759428e07390a2907f189c41f52b7885611c457352b5966216f459b52b394fe29e4541c5bd15054ac62df8a7ca55f15e42bf9296a55b160c61d47838fd61e0a955c0c9200d4aa635286af0af615f41e1849aa53b3434624929d188d343668685490a8e3452686cd0d0a8a3422953c5790afe08240e252a58af215f41d652a38af615f424083c4a543424404b529f860a2f4a94ec543188525ee2bc857b16662cf42de8b3892f331642c18ca892ef15e42bd897712f216f44bd529b83c20a3a94cc2fd051d2bde28f8af6a52f081c0e245198e4e13e428c52959862309416d8bb2a52715e42bd807d00f617a2948c3f10cfa))) (q (q (ReplayFast.packedGroup 6 0x49c0928f1d1e221bdc91587090986120c79080b302f2365a1e0c05f004601fc1e047eb810a1faa0e9c1d31d324cf49a047eb8176026237fc6390b290bb6215934483a7017c03b9358831306640e9405f80be03ac7328e130312057474c40138032004c09d83ef0101096e1f2808083270f2c1ee83cf1e463c646468c8f07aa0f6c78b825b1e39062602f81370312064c176425ba3ae485435a41939cca03ac70980d123f1062602f80eb1c2601e4732801b02e24d5a02fc1891e3e04c437f825b1e46064c78e83df00be374c18980e30032004c3b180fb008200ec003877b1e32365c3f580d101020f841d08f169e3f1bfc12d8f2303263c741ef805f1ba60c4c74c8f1f1e3615249914fd780822d0a78fc1531ba61bfc12d8f2303263c741ef805f0626038c00d80db26e11bfe05c81890032004c37f808102623a64256c0bd018612b237fc25b1e46064c78e83df00be374c07186ff1e36032c0638e991a6e053c78f854301f61dfc403934709611bfe03e86ff1e32096c79181931e3a0f7c02f8dd301c600841f48f1707264c543f890551fae0eea82ad35b03111bfe05c81890036415408782ed07c63c6c05986fea0ab02e412d8f2303263c741ef8dd30046415474c937326c941560c480b90262415417650db891e436a0c4c25b1e46064c78e83df00be374c18980e30046384c01e8763031211b423a8f1921b70f0482ac3e31e36031c06084ada66e34da0c4c0fb0efe201c1ef84ad09561bb40c493551e213fae78886ed09591fee3fd80629faf16742cf93528dff03046cb419383263a6437f8f1907ca008c1e0848709024db470947e380463faa37fc1931d321bfc78d801b269e4de46cb46ff80be096c7918dd300560c4c0c98e99019647fc3c586ff26fd1c1639b852e8dff064c74c80cb00be062c09a85411e42120c08a46fd8e021bd4915419380be374c00c8013027e064c78c914701c60fac9af43b9810e4d2a0c9c1931c2604fc00c801307ca02040688d97077205fc79043b987ca04fc2408555097d064e09f801900260ee478c83e5090e02040c984be8773399412d8f23027e017c6e9802b0626006400983b91e2e0fac98e80811a6e02e4043858fa3fe1db404c43b9a62e399202fcdd30232017c091811b024e049474c8e131e3a3c4473283b91a6e021c37e8f170dfe3c641c9858f1e360fbc94546ff991a323c1f284870dee4ce426146fd8046323464783eb0dee48ac1d686c9267d1bde37e86f68b1f4d2c3b687e907410ee66e981271e3a048c74c805f0232096c791801b0032008406b931d07ca0fac1f78f191e2e3c6c1c9858d077242f43f943b987264c7c1dc8ef10b3a07822c6c42d26ad096e6e980190b1a163c09181271d32096c78e458f8b1a163c76c8dd30032004c37f87051e3a0fcc12d8e990fc6020406793508fc7006412d8e9907e60c4c0718021026a05047098f1105b603f43ba877b0efa1d9c3ca87cf26123c543f181dd050e4d423f1cef121b6471a382c6ff0b1a4da46e9831301c6004c07d87750ef61d9c3f587e30e0a3c5c1eb92fd241e0e9c1d08f190b02003c1f38fd720aa17ac778859d03aa075c12e91f3026204f486d51f39d3202f495e8d968fc70c4c07180b901b64c8478d470581c603ec3bf880726d20c4c00c841908223c7c78d932107b6150c05c80cb09563e0474c846d0262384c23a91031e311bfe2c786eb0e1a038c6e980fb0efa1f3c76c83131e220b6c193458da6de1bfc6e993691a6e4dbc3828f1d024e47cc0718313004616343f193810ec60f4499651f38626038c1e583f123e61d8a3f1cd371ba64dbc3828f1d0d421a7c2c682ed021e03d22c6c0e3024e03ec3bd9369062602e499092fd1e363c5c2c684530bdd1c169b4831301c60064009802307e61c148eb8f170fc6384c08d92130102130c05c8763079a0f5478c8f1b09024c9a909c11b062604fc9138e991e320f3490947e387e64da418980e30032004c09a808101721f8c3b183cd250e3c623f1ce65010e004c1f98019026a020402f8123024a3a64788928b01a24d8478d8d9708da121c78c83930fc54dbe6e98c8d191e4dec08d8127024a384c78e8f1126de48aa9bdcd3726f602e49c0c0bb1b2e4df600d80b2a6f734dc6e980e301f61dec3b78099010e39929bcc0d501651e0e91586f78912130a2d5c77d0f9e0c9a2b0c5610b5304fc263425b87e64df2128c2510c1e096a2c7cdd30b52384c2c793690dee3a6409887830626038c00985ab0ec63c5c05c8fd726f5163e6468c8f024e049478e8f110b1e4dbe2449360a6d300849b746f79ba6048c3c1831301c6006c010936926de1bdc3b1536f808200fc78c936f1de14dce06581230626038c00d93718ec600ec9ab53699ba616a47098e6502461e0c18980e3004601e405c87630082058c78c91e31e411e0e2d48e1300460f2c3c18f190b563c5c1eb93299e3a3fae24383c08b53008c7f58f1907ce16ac78b85a907ae0f5478e8f1b26524c9e7909373251704fc06f82eca44f04fc74c83e7004605a49938f208b53374c08d803d0626038c00d80210b52162c91381c125161d8c0538d3704ae02ec10f80b11b2d4a2e08d803d0626038c05c8762a44f16a42c08dd30b563c5c08d82d5244e1dec3f583a68b533fac78c8dd3023600f4083802b062600840e282d5059e) (ReplayFast.packedGroup 6 0x4d468e0928ca69f083c2f7523b8c86189c94685c924754d2e2df90c8a68f1c7c80f875aa68b13c41a753419f4e407c8c5533f8d86172499b41858ca2147c05781850e61473e31e91cea673191c3288b3ca4af495c332482f8c4e16f44179338a67b0dac99b91b12519433e1ab8215053a3e9c86791078f4a221222bd1070e55115622a84569f3f48dc8368f9ea67316f48645253858e0d4492952e78b924b9a99bc3170da61bc2408c12d102145a638c9168a22f18a488b531f8c524c7a249c3d7092543ee1e690fa85d304e41745223824a488a894c5572251437e38c90de9f771b647dd51e7825a479a82ac3df20a90f0636683c0a403083c90047c58dba1f1282ec50920b91e9e32387a6a6530b2499453278cb24c9a938c64324e13b660228ed8a627049498952e383d24b8a97fc0d325fd03ee09180faa43b07bc90e522d83e648b21a0c4f706814cc6285875aa3eb04d48fa51f3841247ca845c20921153c661f88f18a65704fc99540a187fe0282926c12f266147a610491e8a35f07a48d74d418c4e3502652c6091949169e1f385a690cf192c43351e387c6478a8d6c205235941fe36a907e93df18a44f7517d8a3e45f2429c6d510a5168636a85a084ef07fc13b41fd83fa4932980c0d326014a0e1f09282a65b0fac95251f78dca47da890c6c9224140061f190d68337066c8004ff987c23fe27f6c0351fd93eee1b08fbb20e54ca610b836106794c9e372927aa64705940b48da0a22f445c9384f17859e3c5a990d07d207d4c7e8839270a00b40148a1531587fa21da89dc5152275089636481bf202649dc1128221004e0b3c08082faa50f0ff427984e2a30f461c31889dea30f18a4593928b0c522c9c15d862d16464a1c3129315159a461c98f932123a21b6454f532186b60d945148657043e0a3a98fc2c9153d461e1a9918714bd4c563148b2726130aec82652878c522c9c943928b8e7e2caa943d287153d47462f885f723a14a1e3148b2706da4a1c3a28b28a50f2a7c36c85f10e56072c54f888f111a20f43e0928714be0b1418b8308a50f072c2f886290c5a18c45938b2313be45dc2dd85d50b462c92913c0af0ca60dbc28f8731111e1ea4400826f0c0610da90ac3f3098d484e8648b24a10b082c842520f8cb616d28fcc3f10cfa08342f751f58912044a6e9c5431ba547ce1f69374a3cf1bb419251e18dd216da8ebc03d02421d821a4c1c10692070a8e3c1ef0b0606640d7511d8d8a165287cc22b0512438286dc4b3092d422e2c881c4a0ab07ec09687608fd318dc3404771805e1fa43b080070741002e00587709fef3fdc0c54feb838600948f34fd18dc6127a7e3c0d501613e161068fc69aab05b46aa4f2381c2083433e82c09e3319f47c24f17859a009a778c6350c453b66098908a9ba70f54249c493074134de98c8c8f81a621c2587d0290ccd0a561f183c2851b0a5430b828c900f191c135478789c6139423185308f0736ec23a8db48e134474211441f883e108c31c9282830b1c240c2448b891613923b7c4630a4e137a384c78711211be61c686808def18a491b43c18d7249ba050c0a1044a024a1dec21910a90ede6dd8f79085a3dc2189c6d109461ae487c41d3823647d20c9c0cb1685017e0c981d31c26017c03d935a83271bdc0e98e1301d6374c015805f0626038c01183b71e32064c1e08f230406082410783bd1de23b647888f1d007e0b6c07e877b0efe416440390db09563c8429a853d1e3619e4901442fa1224d221e0c42f1e3a0edc78c81930dee074c70980eb1ba6038c37c937707811be60e98e13085e3c740758dd3076e3c640c986f700be038c1038fea8783074c709842f1e3a03ac6e9805f1db20f041008f1105e6163637682db14c90f062dd805f04220f041db8f1903a6384c2478f211cca058c0bd8fd11d310f061db83c11e3112b62c18b0e885f0edc78c81d31c26017c03f87e28327074c709805f00fe008c0c98f2307be4ca20c9c02303a6384c07980f103263c6c02d86f701d6374c732805f01c608241078ed91e220b6c1de8f1d01fa1dec3b7934907ae34dc2088f16877b074c70980f101e6323464786f9250d0ede0e98e1301e203cc02f807b00fe008c6468c8f076e0f441e683d31e3a3c5c79186f923ae1e0a1dbc1d31c2603ac6e9805f0e123bc41008f1103fa3b6416d86f71cca01fc189802326261dd43bd87f10f2a0ef4790842f076e003c1c981b11e2e16041d6442f80be01dc00d842f26ad0ef60e98e1301d6374c015831300821bdc02f87091de207f476c82011e223994989877b20b201dc00d84ad1d320ef42c690551e350ef60e98e1301d6374c18986f70ef61df43e787950eea1fc402f87091de2080478881fd1db20b6c1018f23077a0edc00781b1228f16fc193470980be01dc00d935700be01dc00d87090b1a10bc78d8f2120aa4d3c74c505583a6384c079805f0ab2480c88c8f1f8e7e14ba384c1d31c261bdc0758dd301c61c2400783b723c21fca384c0410dee074c70980eb1ba600ac732805f06263c7c1de83b70b3e0e4c7918f170412083c76c8f110e1241643bd93128e13030405d87089e3f074c7098e650116010437b80eb1ba600ac18980e30fe61fc43a787530726030405d8f170e133c6c2088d368def074c70980eb1ba6399402f807b00ee01fc00d8c8d191e)) (q (ReplayFast.packedGroup 6 0x27941128a628c6f1b4c16494510c6e41cc593918713be2c8c35c82bb0ae23e649f3821314521944a1883bd111e2234a298848a0e713241b086d328b215c43a489e50c5a45548398aef145a223c1fb944ea8b31d245974637a8a251645938b17129a25244ef82bb0c6e516e1fe84f31f32185c43b5459832a1d2458e943b13c9515ea2783f509c951563a48b22a8a71344432545186aa474291ed177037e44842dd83ed0de20c44179923d0bf1513e328821910914cde35e9336a89b085c3158848a4bb1aec92e544b8d764dc27dbc7310a263eda8e8c6d30d72115a433c5c510cd1e3e0cc878f036141ce58e8aef0e63193c289873088af0b241b091d10e3e41cc22b53878dd2196c2d94ff180ee01d419b42eb85d6056a1d5c3fd0c7202949c3841d06520eac7f854498f620a9a1dec6510779465e14e9196a88f027c1ff8422a88718e41fd9443004d16862e285a0a70f1b2491f86390846107404f83a9270e009aa22c0af0a3e36c2a21c3a908394f7e440902b21560a649ef9360a883118ca0c5025815e40928ccc3172331115e8e88456a0e721e42fe8fbf20e51e9e2e281d10f4d50d610c92408483085414e8240a84f0ff4279878680330064a1a53d581e2045a920c33d20da1c922fcc1bf27a917cea1385f30bf2490438e53a78b924e9aa1fc643263d4e6632c86e527314dc62e49370a87b1eec16f51a98c6a46a2a1dc4f327dd50e60578434a86f18a438e543580ce0412a19c075058146768ce887ea8630dac9fd53b7855a4edaa02c21f280950be09a921495170db45455095908a4254864542d86ae115a8d2c215234950ae3219116a8533f3c14753b7843e49227e2c1d1276d17fe30185ff1f8a3eb2a13c86310ca222c43f91be90330d7c1648147103150963669052906706ac8c7883305c9508e1b7872aa8430a74332541f9f7e20b2a0ec16d1b454c0e32b87170c6a4c0a9dfc3f7277d506e30b8256a83313cc27051bfa37e1c72a0bc64f0a3e1ca2a02c2ad04ae474c8a65081857618dc840821f2809169632485a4a0cb0d5410b863120c943968728850a82b13a43b7c3fd0edd504e279935aa823189c424540f81ce488a97fc1ff25fd50361b18f9ea81707fc16049ef93de1c72a04c69d0af23fb417a5407a3a60a42a02d1d304ad500e37386b4a803085c44353ff806a00cc17d52698dce49a29fece9b1c2a05946cc51698dd245a29fdc6510e552bde28e8af6a7f3190c3148456a483490443c4fb79f6e0ae29fbd3f70a3e145c57d53f7969a145458253f587d6131a9f9c69f093d4fc624c849708ca0f0a9f7c0a702ad4fb61fe93eb89e61dba7efc7150cba3f7a9d6cf570e6e3d12981c3fd09e64464830846908d64eb431151a980e600dc018806d260646a29f4c2cb21594f9e15793e5843e3e621dfc3bf24f54f8e9cf8424a7c30a649efc1a304a14f7610f9012a7b719642d853d9806e00d42cd53d781a221c29eac25102a20bca9e9c5730c960fdc424448d8092437424680f4a06b40d49e8c6190d6940d61669034a79f3c5c35a53cd8cc23db29e5c63908414f262c183a2a78f0f743b053c58dc216c2136c03f007609b29e1c6a10d521c4a9e0c63922394efe3298848a77b011c02485b8a777188412a53938c824e4a0efc07f03bd4ee60e88846a76f19042e286cf0b454ed607380fca767171436786f0a76318e42cb53af8c8a19929d6c22b044e009a9d5c40308023c5c01381b505e919c605386711f314c1623186b4a20b1b248909177037e44143ed930507da09440518ff0a4970fd492553a98c4e172433153a79a82491e9238662a6eb16cc9ba85b8a74b1f5c8aec7a9106209a433281cb22b9207e32c86e50b65206640c881f10ca41dc3008344a747063c0819394a7433b546c6817f1c054e7e306862104b14e768e98156883f106c1f0841ea73700d40188250a733072c2d953879e2e4e1a882c6c922094636369918ca72f1ba42ef53239d42392c0ba8df09bf306d412c4d839b0605fc6fc4d879bfa05fc6c34dff9afe37d40bf8eb69b1336246ff817f1da535569918d551c5d4c8e0b481651b51354e6a98eab1be605fc6be4d53a64638940b68d52a72b13d4053815aa1eb074487a53938b8a19921bbc377206708a425e45e78bce40cc81f4e659e42058c7324fa98d923ea2856c37721594e4631385c91a824e3e9238664a71b43ac088810305ed4e2e303861508394e263238664a70f06dc17a53858bae1b842d94fa98c723ecc7d48594a707018c3fe84448dff1b142eb86fea70304ec08243bf80920efc013537f8872106a41bc83710ad4dee09a81129fe73fcc806849ea1eb1b3c32085c50b4643d437853778c56090a93cc41b084600dc1fd4fa9836e3ea2861c59b24f2070281cd0c308ba143c81c537587ce17ba3e1c2190592074418482690f521f0a9b9c35f15514dc685588310b0e08d4332536f8b7619929b6c0b7011e40fa9b4d267022a04bc17b53658d9a1b6455353618c5a1afc2c350358d660b3c81a84e6a6bf4d7c27084e308d6100c013535f88d2100426f535b87fa029c31e8424a6b30ff47f244518596439a225c45108954d5e0808154a6ab48ec946829f0542223c9aa87a9007e00ec13748878e3e41b44435355a51a223c8558d41111a208c91d85c90d9a4d4c377812d25fa1f347f053538b92) (ReplayFast.packedGroup 6 0x1b1c59847a78db2115a21bc6c90f4e2ccc5508f8d1456412c44787a904362b3c1b58aed086e2cbc8cb845113c110de36487a716662bb4a2a851f0d923e3451580af1542412c44788010ca21a648728b2f0f5617dc2fa8869086e072c0e883af165a19542dc47ab8d921adc5508f8d14560dac3d550e58d6e1b247c68a2b15420dac31487ab8da61a7c234911916311e9e3648aa11f1a28ac34c873f165e43941b991111fea44c44f087410c2e2c8c39c84f706d21e9c596927b075e2bb432380af232e10fc3d550e58d3e44643648acf1f1a28ac10c86b715421cfc5978629110e0d544f082c9163245fc83b88850e3a13ac8728b22a15b21e443ac8151f7e21d27c6c6c915423e34a188b189f1b1b247c68b330436456c5674f8d8d923e34275874116453e3635086c9215a1a64a1d8879102a3e34a1e543b8d921adca1d871ca87b135c1fb8aeca15b051c8568acea87718a43188b2f27ce2782a11c65128454dd60fe81b926e91696020803f0b4950c634f9118a8131a8434f903f0c42139a9f7c8791f0e4f861b3872ca7b7120c24e53c98d9e18a42e290eca7530344058503987ee40e28e0c6cd238250929c3cb2f167616fc59a52b5a5ce4ad29adc6430a3a1b5c39453438dc61c4a334c6290b924d849f08668a62b0aec7cc50fd8d824172818c4c120624584397881d0d0617c487e53038036044a97ed12525b920a628f8828a4db0fc49a150398c9e40e2932c6cd0e51497e2759114a4a30fac01b804301a64212924c2d31f2d03e609380e701f1490ea1e887ea47b4d84854d0a92229486684c92d8a3cf03943b1478f83d21e3a8e8c6b1281146fe1ec93c8a35307ec8f3518f89fa49b2804d0092351169636a85a4a23f18bc8c7511b807e4862878c6bb21e142de317918f035642da872c19509ea4fba85fc6e527b541160cf81e49f1b13dc8924a01828e29a24f1d39b28b522be2ea859690d701e488f48558c8a10fc331482186ba28123d5c43520f61eaa3f4d11524ca4d2a3aac0a704a11d3e8aa80a703fa214237bc2c9217d18de10c833c8bf3191421f93a889db0f7c7fd44cba1521c72157c2af0fd1110e58b84a3161510c60e59386877b10fc33343ab8c86198a1a2c23924b1086e10d84f30755086e1a291d106a6514435c821b06c21b4c1d58431135a1b2422183bd116218e49ec83fd0ae613944f186a70baa4c0c82285de888714d43938f8c88631ae4a2883610da627842b883bd877a1cac32789d0877b0b24446886508b644621d5c34528a2277410d83450da61ae4a28853524620eac2f885f707790eae1b084690e3a21e47c383610e56193c4e94345868a1ae41b086d3075610c427484cb088618ec8bb86c90b764f64378923d062217e415d895a888710c42798442899721b443587571f0e46fa221d1d106a645544fe945314b910c621883ab043614d439386eb014e110c0df88510e95110e1fe80a709ca11ac0ac943b026e0412218c3ab068a47441a984310c76029c52e86c9037e4f64428897304490ef60a3885487571b4c1b0821b0d720ef431683ab09d2110a1d5c3bd068a1ae410d86d3075618f4053915506c218b42348571099650c444790ab289e0fd421290e51639132e2348a26877b10c41de84f316310ef61de843186c21b4c218821a88d313f427584788887142c23c4431828e45821a2d1d106a61ae410d83610da6190c94686292856223c44684e909d620c4411821d248616ec321834522ee0ef658c83ab87fa446c9ad84e507d211a41d6434591d22974476911b0c7a10e498a86670c2e0a647cc421da51a2234411883f0a86497210dc3610c6e4a3444587570dee087410d945113bd08761b086370d720b24369928d111a1f046e9821b043a13b4a1584e90c52223c4188643162e25344a48a5f164618ec92486170c4221da10ec14705920d8435c8637285618a410d928d11161f4c44788310c860ef41a28213043a4924410421da2aa280210dc3ab028e086c16483610c6e4a3444587d3068a17dc10983bd0eae223c4188643246e4944457421b85920d8431b928d11161f4c1a282170436087430186010bee0ef41d5888d0da61ae4a1588650996118422f845d0da64a3444687c11ba6223c400864311561d543a7874d0f3e1fcc405925f0b9e17342e281d507760c2418d89d10ea6110c218525fa51a2234411888f1062190c36986630dde4d441ed831b0955374e01f803d061d22be0ca83610c6e22bc35c942b09d24fba410c361251a222c3e9888d1046223c85586d305920ef41a2860110ca117c22e882126a620fc6a0925d0636374a457c3ab0c6e51444f088af11565172928d24922aa27f2924d17724a249221d5c3ab0d7218dc1b0942b09d206549f74821a2aa28aa1d5c6b90c6e0d84a1584e90c524a344458757246e51440ca888f1062190c4d688af115a22c44ee815702aa040427683ab13c113b635c942b251a2234411888f21561b4c91d9353107e350492e80cd06360c6497e882109d90eae1d5809f24be3ea2a2ec361251a2234411888f21561b4c16485710d7648ec9a9883f1a82497443280cd06360c641eb845d1ff551660d68588a0e70b24a1883bd111e41cc4465453828e0ef2839c86509a2513a31bc63720e618dca288749129a25244ef91d106a6089452f507392ae256c8e8945106a6)))) (q (q (q (ReplayFast.packedGroup 6 0x215455f46d18b92216c42c88230eae1b4488a941515912c0622e814709b5215e28a814707ee51343eb881b10ae45fa54ac741001d215e34a84da8bbf003c350837306950bc639f800f801e2a5405385df086e1adc8aa943114622c845808b3d26720bc459584eb27be4452178c00f152a455451884370bbe50c45908b0126722cf4053862d0ae206542288af3272a2b5c1fb82f1043241041288857249d2c0605388510e92068c595936109d642a254ac00f13d2003c21b862d0d6e2c0454a8ad706aa3e2a54ac00f16022a5459e84370d3e4464590915b1f36220488a84eb0e922caa7cdc00f14621a7c88c8b21086e18b42b893bf15e52a560078a951603085c10a8ad722b628c254ac6b7086e003c2ef8f9b0cbe18b42b8869f16020d5456b911922b62c845189339152a216442783f715e52c0631690c7110220c45804f9b8c5a0a74518915b15ae0d5410b8f8b910e2aa2580c6650c8a2bca54ad33928412a161aa89e88e9f21e486346d18da23ec2109c5710425177e21b86c70b92003c59e8a95150a50c40078b21086e18b436385bf0b76003c2b8869916722cac2ef84eb222a220443c8fbf16021d3c4f44b0195e60fdc4448a3122b6453c56b4a95801e2aa2542c7490d8e10dc2e4800f167921861fe853109bd20fe2848b008f931724323829d20551eae54a821b1581003e00787ab001e13dc363851f1526086ca048abe8f5b2b3410d8a9e8f57145c28f8ae88ee3145c28e8b0a8b972b2c2758acc872b0914062823e8643159c2b58ecc843b205488442138c5e2222056c1290316415c190400f8d8e10dc16a86b7043a084c007839513ca0d9c05643958d6e10dc3638213001e0b541b39155072902b6366872d111e42ac316821b0ae202b491d9353107e350409681f7019a0f6c3b887c928910e561ca821b14162a9410c9354801f084c35b84370d8e003c2e587ab1002087431686cd06ce11e4274874913be4f9c3389431145210e458b913b15d51eae36687aa8b97084c36386cd0b961eae44793e08b970a64109821d0f520aec1b382b5133e08648a189d08427087436384370426270c3d585cb15a51eae31694250c861724447888b215620c43ab86c99a824d843318665222a0e7c0d18439053213a48fe863d0839172e109800f0e922b3210ec213001e08745668213043a1b1c21b862d0d9a1adc36485cb0c9e505c44793710e922b4a364c213157d172e21b862d0d6e0fe69a38a86843b1b1c21b86cd06aa4fbc863421388a2456c21b862d001e15c410e89df133e462c44783f913ba27449df821322f10fe645688b12689087634f911922b61b1c21b862d001e1adc10e8b17144e19448c583c1111e4dc43a48b1c843b456c21b862d001e15c410e83f9111e172c10a93bf0e922baa2e5c74914510fe636386cd2316505c50b421da2b61b1c21b862d0d9a0e5439483c1043a223a1cac6430ca228b210ed15b0d8e10dc31685710d6e4dc45168215277e2bba007c00f072a1a8410e835b0695087627586c70a6a1b3421b869f043a446458e86c70d9a1cb4447883d1002456c21b862d09d215c4364869f0d3a1a6c34c93090c6a44649188a271f1619441fa8a9d2696470c32a8623045a49ec1d79283083a10e4a1c8ae8872b003c36386cd086e1adc316911508f221e41b78f87282e456c50b40ad8d9a50948d8925c801f1b1c007875b11161d5c10d836d0d9a10dc35b869f0c5a445423484e91509003e21b87ab11161d5c88a90c7001e2a1c27586c70a6a1b3421b8367043a0d54a188a27163a4f9c918400f8f56222c3ab84370d8e445427584e9111a208c4478f9b001e16fca188b1a801f1b1c21b87ab111e2234411888b0eae431c88a84e909d61b341b7821d1f36172c2dd862d215615c45438355289e003ca188b1c801f08641b786c70d9a10dc16a86b70d3219542ef85b103960ebc80b8861244e02b405582ab0f621eb43c983f9001e0e54a2c4f9b886e18b485586c70d9a15c416a86b70d3e1bc437793610b0a04b425481f30f922a167cd8aca8f93513c1908395217a1f223d5c6c70d9a1cb4a0b836715091b1e21b93650f5618b436386b728aa4d1c553468f86ce1a3a888c50b23151eaea2b945126ca1eac3638ad506aa279c88888791f0e516c9f38a2ea8b719441b2872f0a0e2bc2888c6c728a210dc88a84eb2221515ea289365086e1b1c34f833921ca28bca2a918b11161d5c88a84eb22322c7aa2ad3650a16514280fd01f0e5d4d963639365167d115e1aa8456a8a7085442754518d8e2ca43a487aa8d1f1cbc39685fd0d1d513610c93bea87b13ac59453658e7e1eaa839c88f23151eae83987ab0d8e2cec58f8643289a50f49b286c715aa10dc4ae895f0e56222c3ab911509d20d3aa1ed44d0f561b1c59d84370c5a41cc58f85710d6e1a7c553942b24e250fc274888f06aa515ca1e544d8f561b1c1b3836f21ca28ba8cbc36f232d41ce3d584370ae21b1c35b8b3b15e218b43229072a4df15c41aa944d1102431a839c3f70a262a9c9b2872924de223c8398ad521ca1144517888913cd41ce8398355287b28bc8aa89e6a877190c3974807842a0a7440347ab8f561b1c57847ab8d8e2cec3d586c70e822ca436386b720ba4446a188b1ea1cb456c56a4f8d842e2cb61aa888695db1d0459447ab8d8e2cfa21bc4370d92) (ReplayFast.packedGroup 6 0x98c5cb81d1290618241aa89f525ba095aa43c5eb0af215ec55a8ab90b7e16f455e8745157552161ae948296ab17ac30883890c3651d41bf828f0af215eca408a3b14721d142df8b54a9072b440e88a148bd71ac430d837f1f2e18441c49475051e17ac6438cdf193e33b41308a150676308aa40c5790af628ec51e85bd14712d565aa8abd03a228fa41cc839179d51f6a3e8cfca8f751ec61f51bba3760f7c1ee8d08a37746ec68d547f87a60f4468d547d9a26167c63f547b9856167c628547987b20f7c679547798c24c1c63d54758af615fc94054738af615f41e1547199de160c631546f847208f462b53eb8af215ec9f58b32a8db246c4c981d111c551ae2c18c66a8d34ab4628545f8c361ac481f482190422952a0aca4506a62a422f5c70d0bd5405659c81d1155117ae2bd820f0b76186c35885790bca17ac9a5945f07e61d241c5837f1f2e51a4a0a89e9202a068c91e8b32a8d32cac665835515ad507e88f941f24a5519e107934aa8cb15e42bf93cea8c730bc11a8c34a13f518c84f50158c36182480a546386ae0d5452a545f8af215ec107945ea8c31844304870d0d01517e1f685eaa8bb2fdc0ae8c22a8b72d8461782371849516612b81c2a8af2f445c1816517f151566128c3105ae30d2a29c3f30fa151460ff9042a893182430d82532892327aa26c1f303ee315aa24c69d0d620bd465c8c6f19be0b5c11a89b889af0fdc26b54398d4a1a7433c8712a86315ec2be84870789508662a858318f5505630c860909d21072a08c4f320c150261ab90b0a7df3e9c91b89cea7d72ce42df8b3ea55b4ab46124ccb999630d204ec6b1109e186c2bc86090afe1a7417a923f1f6240bc04e82568b0b15e42bd8584a7cf0b6c91153e38d621a7417b4fa18c3218247d053e185b6319a9efc6470c8228ea2c2ca7b0b7a2a02265c4cb0b094f76163835305bd4f460a7841ca79f08140e152eb98a24bac61753c998d2160c67a53958c3218241f48422a43330ec5b88c0d0186048c90c537184ae43de91f809d205d1aee6318d070b0633ba2d1c6cf0d7616fc87b85a2a6cb0b14184535590d64d4e1f78458a6970fc43e850c5801e4ffc862445587de1154263503d8c5240f299cc63b0bae4472997c9c10a3e1d044e74f739ef636f42168f72a6531ae49e453058dce118c8fe527b80ce01ac39d84c6a4cb193c932526f8cb21b949de524f9daa167c76352278c62514a8f8c035265d1f8e1f287e323e147f60228049093d3fce3548ff2a36314f475d418586de06128bdc0eb22f5096e024825aa31703447f8838ea2df0db41b78a0ea2974fac30a9268a28b1a449df50198c9a406289fc6510d0544ee10582c0a26f18c4a16510986be452a882d15f0161430e0af8db0a17b0814160483ba08e20ec42950b387c60f1236dc6890e3d192e36d864a8807003c38b861908064f3a854c71727a2139a81ac00f0e2e118c29386e7206a4faa83ac6311f19135e28a84d6a0db15c4a084fa1813e10923e8c57b0af217aa051c0a304a11a0e3e886830d123e82341c72b0d061f4282bc355265141261b09270a08318a438f439b8b7216cc1cd9334a0330d7437b81d1216609a27c5c21f1f15405e10783368403003c0fe81dd04020bd27d8c20903853e6e912834b097a1a8435482d30c1e185c11790c324f60e5c013464b8c9640627c5c65d20e935068b79130952b18b482448878e2e4c12427c00f006a00cc17c450189f21402368c5411ec11b1e83686368bbf18ec88245cb8ef21d4402780fc886f07c415387b10f261d84178c0050359003e00785cb152a177c21b82f1164e2b4c275911510f2205489b400f801e172ca18873f163919a639b8e348b9710dc31685df001e1b1c35b85c90cd2172c42786d11595213e2e586690d8e10dc2e4862d0bbe13ac88a888110623e2a2e5c6c70cd210dc2e4862d109e13ac88a88811062215443c8fbf102a003c2e5865d0d3a1a6c27f90670c060fd434a914506aa2742427c6690b961b1c21b85c90c5a213ca188ae913ba215442d87ef26c2068c9ee484f8cd21b1c21b85c90c5a1adc10b8355218e221c440883110aa2a4a334c5cb086e2a542ef800f0d322b34427911510f220547df8d4113be085c1aa8f9b0cd22c5a7cdd12509ee1a560a3913f0d2a13526a0c4370d8e17244279115110242ac9b081a3152a003c2e5865d0d6e1a7434d914515d61914815829923f9213e2ef8a95159a172c21b884f218e0d548aa89de909f2a542748669162e177c56686c7086e1724440883115d618b432283f70cca198c9378299109d19a62ef8a95159a172c21b862d001e1adc34e8fdf13be085c1aa8887153d172e3638a95086e177ca1885cb0cd22baa427c4390ce2277a3e4c1a30ea919a621b86c70bbe2a54a1885cb157e1f2421b86c70bbe2a54a1885cb0cd11f26a188a95086e1f2488a90c706aa48c23e4c6b7086e1b1c2ef8a952862172c4408a171062172431686470cca1f2414e92308f931f244e846698b9218f40538605222a220485588311a824d84334839f034610e49cf84208c0b13ac57445cb8b9218b4302885510b621643f787571a824d8488a90c7073e068c27484eb0b960d544ee80a70d9318f49f146058c8a17243168571162e2b3451483f7289a0864937884f0c0a22044ef88590fde1b22368c6d11f17)) (q (ReplayFast.packedGroup 6 0x33ea570ca3d19c231ec01f802b0af215ec55d875d0796246c1778cfa9577048c55cc37d187529ee1ed92cb19e61c441774a3d98f628f463d87af0712324c0f58a7b19e203341548a818af215ec32f866119f61c342f24a7b98f60e2464981eb007e00ac2bd8fd319f6246c540875d019229ea540c12314f70e2c61d4a3d84c20e246494a3b86fa27d661d815d1819264e01f81ef0eb9246e1e5947907a623eea188cee8fdf1ac434e82f723991fa6375867b8af215ec33d46cf8c3218249e8464d824603f22f5c0bd01922e3a2d1c203269504be2df85bd167502b62d1815d02be2e0204ec0ad025e1fbc04e835b0c3618241af8369142a1b3c2f582ad04a517ae056835b013a1fbc097836906be2854367857b15a229542bc88fb0bd6273c3f481ab062e324432648fb86be2b823f7c0ad06b6186c3588f968d9f184430d857b1f9e4734147409d8fde15ec2bf81e5015a04bc04e830106062f5c02286cf147628f463b46cf825e0da4056409d91f6068c30d80ad06b63fd42bd857f0fde07942f5812f18e6521404e899328c902763f785790af6186c056835b1fea04bc2bf81e50bd631cca428a39147602743679489290102762bd87ef0afe07942f58c7328da027247dc5eb0d621a7417a47ef815a0d6c2f586110c361ac42bd869d0fde0a3c7e782f491c708dc92c47ef815a0d6c2f582ad0fdd216e332902920811fa64e7857915c217ac2bf81c70fd229523f7c6110c361ac434e91d105ea519414746cf99720c04643464d98b231bc18082a718a904be0978b551522193455d82bb137e51941aa86ce8c9b04bc5aa857b1572238c508864d0af22ad431682990bd61ac434e85bd0cca216c42c87ef0eae4d8486381a305ea5052471c12f0bd61ac434e82ad137e51945aa82f5282a1b3e2bc8ab50bd61ac434e82f511f504be2bd8ab90af22ad44718abb0e8a2af42df812f0d9d238e2bd8ab90af22ad42de88e30d9f1b3c64f80ad06b6184430d828f190e098450848e38af604be7e788e2815b15ec0978ab90af22ad405687470e8a2ac455d85bd12362a040d1923d09d213ac8308aae923704bc05687450e8e2ac448c891b0e164a4c3678383071a3e144bdcce7187102b62bc812f0af62af4056867b0d9f1b3c471c579156a17ac30d86b10c121a7447148fba1622912367c91b0bd6027495340ad8af604bc55c86cf0af22ad42df86bf0bd633b465c8383070a2a0466f8c9f18a2068c0fb80c926c248f485588730dde517c2a28a9106a602b2471c25305ea26fca048a44905f15ec2bf81ff03c117064fa8c308b472f4c0b88b868b0b021c92c433f828e13fc275833e854f15ec2bf820303c104be2d1882f11c632f4a2f85eb0d621a742c28bdf025e45ec17b412f8706323409780bf018a2e548e98b6c825f17ac651812f0b0a2f7c1c18c8d03ee15e453d862d0d7e29542e087b128020a9a2e0c5eb19460e0c64681f722f62efc09288ff11f615e43e587790b821d841938cdf07961bac3e880fd00f6038c08845c191f629ec2e087608b0b04bc2f58ca30d6215e42bd857f0d3a00f4182811f18ee07840f282871f963f3c0f38203172a323417a8cdf017e23ec53d85850b821ed2097c5eb0af615fc0978c7703c207941438fcf00f62e5497990ef17be05c4603412f8bd6328c16a85790afe0c145ef897b022201ec09781c5259d25ee16a85eb194615e42bd857f0afa03ac96792a7038a337c03f859f0786331a471c8e30b46184430d86090af62b8c6528b53055a25ec1294b538c361ac45028353207e2852571c61b0d6240fc84f4a818bd633b41c1944891c720bc2d185eb0d621a7417a88e3147b15fc2bc869d0bd61ac417a8a81038601fc7d8946515c615ec34e85eb0d620bd47e782f70c22186c2be945f142a0a3c8bd83c3147a2b940ae838528f52b965eb8bf70b3e2fa2571c5eb0d621a7417b917b0bd615ec34e86b105ea3f3c51e8a81028e0d54a0889ec95031a742f586b105ea068c30d86091326213c12b4a3d97fa2f441828c00909f1ac4427869d21ed264e2bc857b05320ab415d8a39147a520431693df1325238e2bd8fcf0c22186c2bc857f00d2010c47181c3055a0a424fad29f1855264e9c79360905f15ec2d18a3b0bd61ac434e882f1946264c4fa82f723a245ec80a49f58af627d42bc8b530afe071c8588a80932715ec308861b0c120ab4129825712f73f3ca03482f8af61ac48878ad11322264c2f5861b0c121a741aa835313ea2a0415693708fd306ac62c45a392f615ec2bf825d03ca15e4899864d03a231e41c183851856517c57093eb0d7e068c4178ae30e8a1d245728adf0fd215142d1513392f615eca2f8ad0a02b2f7c1828c7696ab186c358913292f725ec19c857b0afe09740f281d116a925ee4bd857b0afe09740f2857916a618b47cf8a81290615ec80a54838af6264c2f58c8718f20e0c04e53eb8bd6186c35886090d3a31dc12982f5213d25ee9f5874512f52d561bc8c788bd751d41bf9487290617ac1ae8b5518f117ae2f586110712186ca3a837f051e15e42bd9481147628e4a44c7450b7e28faa41c5eb0d62186c1bf8f970af215ec5708ad10b7e32462de8ae50e8a2b8a5aad4870d62186c1bf8f970c220e24a3a828f0af62d54a428cbd06fe15ec30883890c3651d414786b11f2e2d54a4394851922) (ReplayFast.packedGroup 6 0x3fe461f437d813628f404d8a471236286c30c86af0c361ac42bc857b0a32341c5e2837d029e029c2728c0f198e40fc2de855515a20d544eb45bd93aa0d54561455580560f74060803b0b7a170c4c4811b024e2fa467f81791a061554427437d8a32341c50d83dd01820df250dc57b0c0b3fe467e42978136181414b8a7a9237052c0a6891a852f291c51e83af0c2202a430d857b070a338c50d882f28fa31fc14b82671439286e6718d130152184430d85790c1215ec3408c970526099450d8a1d0b7a287a55dc11b23cd1dce2bc857b0ee529ee6218a3d87d24a923b9c67d201d181604d83cf0c0a28f46248a4708724cb46288c47018200ec20c8b610052021404c876d0ee641543fe8c31088e0e249754a478af215f49b34a3d8c0a28f404d472586aa1c9251ec439079e030451e837d8d62246c30d903f09e6053499685790afe15f4952936700fe291c0e1837d175e2d6c5df8bb5047a274c0a389c0948f186c358869d194a3e641c382f686fb00ac01d85790afe070c1be8c0716da334466f8c5d0116026409381f521310df634e86b105f6186c81f89ab25e60b745fd817706fa317a51ec6190c361ac42bc857f0d3a053c0a5903f19aa2f2c88691cb0af215fc0e38a3d18d1181630c8439079e030401d809b0c1213a43028bf91236052c5d79447221a28ec9524a3d85ba26ae5238355135528ee01b85790afe15f4035807f07da0fac01381c31846305c0718bfb024e07d43b149f5846a46ba48dc6190c12108a326c6a50d5e1cdc29785330aa6126a302c4e90c321abc27286050c99213e241852a8c9b13a4357861909ca10e430d86b102ee193481f8abf028e0d5457d91c513a5193661a8385197914662bd8ff889972bd428c40f78d7e18b4265409b981a03dc61d864d01ee026c0ab40f7832a03da04dc09b1786053461d8c0d01ee058c2a88cf681ef026c5e1917b123603dc35286190d5e18245f3849b109e3f9c95449eb8d4a1abc0228049093503de48d80f709062f9c427809b178627d447dc6190c1223ea48dc09b178649345f3884f20c214ac07b48fb82961092427c09b178605344fa47e9808646223cec3ef25a9137e1f784c4899b03ac81743c58f3a1f321bdc6790bc903de30c860901ee109467b80f719ea303426686190d5e137c04d8bc30c361ac40a58c3b198640fc29d896f15b60d4c19d835514da33844f5837f109d0aa62bd857d216503de04d8bc301ee053461d40f799ee058c606409b8552026c65480f703ee07cc64987ef18c10aa6154809b195204941bd8be701ca29ec07e8a3b01ca00f4678809b19520494015857b0afa1dd43bd878120b20f2c96583cf19de0f14236810d060a0a9c63d437b86f61dec04d8ca9024a30340738a3d01f90dee1548a3b06f51ece0ff86cf84f2410a1bdc2a919e20dec04d8ca9024a00ac35286110c121a7482c8041007e00ec6778c7b17321b3c03f83e507ce410c6798cfb0e2609e43768c930d02198459d46cf80560aa4678837b013632a40929059008251cc677437b87960f6c1e788fb19e50aa604d837b181a039c04d8ca912360494015857d14f603f43bd87b30d9e30ec3f48c930192058c0ae815f19ee2f9c5cc91e320be03540598cef04ba006c02082a90222403482c865f252651fa3f4c09b01ee1fbc60680e71952049453d80fd0efa1f3c3bd8795123615ec19387e9105e33eca3b867f0b924ac2367c38d0d9d2ae611b8a808d9f324c55c8c61181a039c04d8ca9024a29ec07e877d0f9e1dec3ca891b0d9e2aec11a8cc2957715e42bd89b5136e46bc55d8c7b054e33ea367cab90d9d2aee04d8ca9024a451a55ccc0d01ce026c654812514f603f43be87cf01ee15e43f782fd192631ec7f08301070a3382540c087018a025a53dc09b195228f616c8cc2923715e42bd81e703f607dc67d8c930cfa0fc42f446cf8c361824129437b81ee4f8a04dc91b18760dec8488c0d01362dc4367838719251b3e06286cf25ad246e606812314f5026e606891b147a324c04d8a7b9986039c1bd877701fa0b5416e92af18c1026e09e809b01b600c41bd8791024e046c6798be707de3f8c76c8c7b040e3184661823525c528f604d803101ce0dec3bb820b147a03f4093811b19e62f9c1f78ed8947b15fc2bc91ad18c20b74661491b98763034326d1d302be2e6204dc02b28ea31ec01f8a3b0c9a324c0f5809b1876048c51e825d04c62e6496e809b28ea31ec3268c9303d600fc48d802b16e21b3c90c4a3d99e22a0448d87b481371934649837b1476424430c860901364f445b8409b81361b3e2bc857f046208dc8e48c608c9b0dec3c8947518f628ec84886cf173219345b88085012e08c4a328a3d18c119362bf8579235a31841bd877719860b7430c8609083a053c6068c3b01ce1932367c37b14761ddc0218ab918c21b3c61d812314f600c4046902f01c6330c16e80fc94f751d463d837b0f2228ec55c8a7b18c12ae6105837b212215e42bf81c3235a08c45b892d718191b3e1bd879128ea31ec63086cf14f72dc451eccc3047a4b8a51dccf1018e032c5b886cf1875246e1e5891a86f751d41bd491b8af215ec53d8cf086f70dec5f38a3b19c205cc606437b947a338448d837b1925246e51e8ce11236032455c491b98f607ac51e8ce1007e00ac570891b15761d7248dc91b0e1a))) (q (q (ReplayFast.packedGroup 6 0x10345ba84490cc20e245b349b5805600b401489b516b5264ea3a89d68fd71064964458f813615ec7fc80a9013615542068d13019604ac8dd8d07008214645be80290eba4244952807901321fac04180b31755146604d84190aa9002604d85550a3200242c7841916f9262607387628b1f026c2aa851900121a9434e87130152103420c8b7716ea2da437685490b1d146630d85790c1215ec2bf81e70a3207ec0fa81ef18b231cc7f481c28a33079c2bd857f197207b40f08c868013002405489890136155420691bb0a3202a40618029013615e49418fd71a0d146604d8555081a264c00480a9018600a44c491bb0a323f5c6554993801202a406180290d4a1a743898989013615542bc8993250633fc8ff876d13a9264e376858f89ea2ca2004c0a91312026c2aa840d237615e495f8993178e163c6588009250633fa004c1fb0152030c014809b008247fc3b680290eba1ddc2bc857f254a01fc04c887d001208c407e81c327c1163e054809b0aaa103495f89890a9232b40fd858e8c0b146404d458f8152026c2aa840d018615ec9768605010e00a42c749938152030c014898901361554206857925064bb404380990eda264c8ff8cff0a9233f24c9c99303f64bd2501c5790af6280c3e84a1b83f207c40fb8c6f258232e2501d4390bd1275604c8087182d26d65b192c116d1264e0fd81f5195a4b0463244cd808a1332222c3db088a421c2554555813615e42be93670aa9246e0f48c708aab026c51e8554909f03240618b668b1b04ac08e8bee8aab02a404d8d0d237627544da858d0df2280c2aa8ba11712264c48d45558152026c01b86090afe15f42aa812b25c204745f780eb008a511c0134555940602a404d89d5136a163437c85552376213c50d81f503f20e2462b4a1b813627544da8a1b007602a46868b42943700b45fd4a038b1a2eac4278c22923704ac016891a93af010401f8c7c8b1b186430491d30845155604d89d5136a15542c649d580fe4a924dac6190af215fc88681c28b1b02a437c89892376343404d858d17562e445c481fb005a2d0c4c9c0410a322e6a4c4c12b100b04a4658458d8b1a02a44278804923707d45a1484f82be02a2402c16522f62f422c6c0a90df246ec04d86190af218242bf910d288e4a9403f81c30b1a00ec0af8a3b175d1636358869d05f21a943898bab17422e445bf858d17111be606592f08aab026c95291d3272903de59285bf164502a604d8555015203dc37c47939e3e116237cc6110c3615ec2bf92a500fe4e5496e838d070a4a6a367c1f7244503de2aa809b081a4cb427486cf0d4a18442bc86090afe1a740a7814d254a01fc1c6838b27c61a0438981c525e60df464f8b7d1972337c637823901ee2f3a1bec57b14ee0df409785c914f902a636785550152026c37c8793265a10345d08b7f17561a9430886b10c121a741c6838b172a0bdc3408b910e260b6495947938d4a1abc3c9856d0ad6156c5ce851917422e9c24a92b717351e4e37c906117462dfc30d85790afe0e341c593e3172a2e3c7cc8b91038e0b645c48235136213ac4d946f9947a246a367ca4701351556054809b0af215f45c393670aa903de30d86b10af2182434e81a305b60be412a80f71369155651e8c510aaa30940fa802d008600dc2bd857f18860f7437c932d188e213c61792eb0d9e0334402879323ae2f4c075902f011a516c9408c2b235e0b548014805819a2fe49968c470eda20144c989891891264e20c8ab916c126262a18448909f1be49968c471886314402180370d4a15ec2bf857d0d3a1ecc615884f018e2d84046802701d62f4c1c48c310e261bb41828ab71ff251ea427c555184a1ecc615819901a61be49968c4718a2310c1ee81f5005a010c01b857f0afa213c5b0808d004e03ac5e9812122360c1c1828c3906fe30c2427cc2b007e2fe46288c4307ba30940fa802d010e213c8ea875c909f4cb4623812d071230c237ccc5118860f745d9884f16c2031c37c8989024a049c6189251188d26262aa8c250f6630ac01f8c5103ea00b43ae909126922fe237ccc43109e2d840638c5107ba155461281f5005a184430d860925d61a04a2d825511762d845d98bf925ae1db437c8760909f2ecc42786f9824e1be2427c0430afa15fc01b808d004e038c5d98c4318a2155461285791312033461787b31856066496e825d132603f43ba8767243a213a4c9c389252926266288555184a07d40168c4307ba262482c880f0ec2201420c932d18920f742bc857b188e150c22492e7096126262bc8041109f4a0c61f46f9a65a311a367cc3118a21a9434e84a10dda1c4c367455598a2155461881fb147a310c1ee86a50af215fc34e932d188e1c4c09686ed0d9e46b4a328b6104624a0c0638c3f008221f2367c6110c124bac3408b3a8aab314451e8c430af215fc10392af2582070c16a8bb3265a311c0938555083200ac11883dd0c3618245b08257018e00344c986cf1855155630c910c86fb15ec5418a76852f052c21140a981360a5c1be819501364a941f4857b1ff215f42bc93670aaa01fc99680a912361a9430886090d3a0e2c38986f90c22186c2bc857b0afe0e341c293e3052607149798a77025e29f453f8a0314e210fc32385c38c4e4e9a2aacd13085a341a1bec57b1ff230fc2168a7a852f026c2bd829706fa) (ReplayFast.packedGroup 6 0x358c01f8e0d241a2fd45f9800500f2034c06a8e4300960a0c14382891c72188c98890d71c921a048fb81ad154a0db44ca404b8076358c00280d51c86033c69380d31c3601dc01f8e0d241a07740f181fd033e16bc2d68e0504aa39243408237035a22ea002c03b1ac600fc706920d17ea09340ef40038096001c00280030002013416e85cb23d506b60d686611c35077e058801f003a023c0488fef03be0f0a126c03b1ac600fc7068bf517e643e405941ad807e383401d8d6317e62fd4906884f0cbe00fc706803b1ac609e40ff80d3058206b41c48e24835b093c693803b1ac608c4000804d00a247b401f8e0d241a00145fa8bf3109e08c41268e2f1c0a0b5c0d6484f84f24bfc2d78c8e907348b43f5d1dd262516a633083dd0f690bf613b80090d5e1ac42bc857f0d3a16a417e8bd302962eb407a8bdf0fd22e0405f87eb17b22fdc8d68bd51faa29c23f5c2fd018202fc5f5858f17b1170664d80bf1745112610d8a4885fb16a4004839f0c3218242248151083a09dc2d4844902960bf450f857f0af246b4004839f0296163ca3486b10c3640fc61a857b0f661fa43b9947b02022b441a98a7485fb16a4224827702961ac430d903f185e02fc0668b8718861fa43b98101186a186c30482fd04a63094a3184ad935a0d4c4e142fd8af215ec96082fd254e1704a3d8aa2889316a413b86af0d6203d43f48a1f0d5e1ac407a84ad0b5200c402b86190af215fc34e814f09ca112406080bf136a15a43f591ad0b1e20bc7ea883902e2306a41cc009073e15ec8e18fa1205e012441c80490012039490288ed198e0b7463147eb82e22ffa224c0090fd2015c5bf8b8301ca48140ba8448895b16a401886af0d6215e42bf857d0d3a1fac8d6884f01ea291c7ea84ad16fe2e545c482dd11da027c01344ad8d6216a43f5884f148e1a742bf8579235a3f5400480c1136a163c2568d1b1792319c6688a718b064b424dac171182512b62bf85a90af246b400489d50552163c4da8bb5257212b45e749b580120e7c2bc89b51a0e331c631947125a1291e13b8a1f815a2fe2427c5a90d5e1ac407a87e88fd709dc3f58c2f176603340728c430ee6213c61f47eb8b52186435786b1029e139407a87e90fd6291c5d08475143d291e23680c1017e325c64c82a908ea32523f5c05b148e287c06080bf192e27543f54a1f971e2e6c50f92d2948f1abc02d86a5075e126c3f580bf16fe26d6072884e8fd300c42bf857d0fd1213e02b89b48fd732645dc8c9b01ca42842758b0a8b5309dc02b8009109e03142d48a4713aa0aa45388c95185e2f643f5814d177203949024a71948e16a44ea82a904ee00241cf85790af6163c538882f070e2f4c6238c5128f630fc23a8b47255a4b040a94a71948e163c2d489d5055209dc4178a71071a1a9434e8713186215ec6238c5128f61bb455b4a71905e0e342e049d58d4a1abc4ea849a948f291c42745a9909e16a4523c0c704ee310c062838d192d16a652380b907de29c422c87450b5125e6004839f0b0650844bc830517a929c61f78a47109e031413b80b9185e19fc22c4a47947a00241cf86190c12158c2124a3d80120e7c51dc6190c12108250fc2a913ab0f8c954484f909e2dcc5ae8b5f017205cc0b88b6f16b21dcc5ba80b5019a09f45b3484f909e015c5ae8b5b01ca26d69028008909f09dc5b0814d0fd700241cf86f98c32182421245558fd62d7a13bc0c304ee2d7c13b80c30aaa02f45ac92c90df21fae0b08b6e8df309f482f42778aaa032c05c82770df2023460985eb02c2338a13bc57f0aaa02f42bd91d30fd609dc5cb816117051fae05e91d30fd61dcc5cd80090aaa163c5d5857f0af246b45c48583171a167c1c48ba117561a942bc857b0d3a1c4c5c886ed16a11fae05e91d30ee62e6c00485550b1e2eac2bf8579235a2e242c18031017215ec1f787eb170220bc5c6859f130242145c8830515651fae1f78009017a474c3b98b9b072615542c78bab0afe15e48d68b890b0600c405c8045026a42140408b9103fe2e342cf87970fda46fa3cbc19900b601643cf87970fce075c98383170ba51dce2bd857d052917ae13e80b08b1f0fc43b94555909e474c2f5405d83ce07e40fa805c86f715e42bd837a8a3303240c5444997364a8c5d340a981864c9404dd19b2691003607f87772665002604d932d0136291c0048449001a346c0f794751901003604d85550832112428c81ef0fd6002404d8555081a02a42c78c7f0a9200322c7d4750011017630d85790c1215fca2c8c56801b017402c81e70af215fca3a8bb716ca42bc95781c305aa08c400645198fd6112402e805903ce002404d8555081a02a42bc857f257e2f3c2c792af03860b54118851916fa003600693328fd7112400492c10b1f51d48574449813615e49418009062214644da844916ee02a404d8555081a342406591bb1326305c0ae934917de1db43b0917b25c11126004809b0aaa103405484490a92163c0648389192d181624d852a8b1f02a422485490012026c2aa840d237618144c9812b0622106460989b516ea10be217875c8893026c2aa840d01521fac2aa809b081a46ec004858f0c0a264c054812b0622287c4da89d50eba018c84887fd2692103460984490cc20e245ff49d5932602a40958311136a018c3fe89d4943f106404d49d58136)) (q (ReplayFast.packedGroup 6 0x115c037806d006a00dc0388073049a1664908898711660d5448686f70fae41dc41888852636261439d89830c8e0a7431b45998b2e003c2cc82551165166612685972176166231bc597001e115c037806d00e201cc37f873d130d16661aa85d7035a005403881dd0c6e2164332869506ba1bdc83b88850e3e1ae42cc89848d2b243431989108ccb165c007845700de01b403880730cbe191c14e86650dfe16ec4c38985103e1a5231bc7d30eae1bdc38f86b91229175e2cb800f035a0954469424d8b2e00d401b8625242209322ccc035006e165c00785990b76484431986890d7218dc59d87d70bae20f448890c91315214e4298596917b36341318e94914f42ec2cb46b78d820d4ca1a4597914e255c472806d00e6229c464874108b21cf447481ad006200d401b864511fa236459486c10c5210fc20d84e911e21c742dd88810d6e20c44c28667219e0a642cb88bc91fb232431488fd0b76229c0d6801500e21adc34a81dd103d23f647486bd11ca01b403988a711921d0422c8031006e106c478c4e90e3a22044188855129123960368073114e23243a084590e7a23a40188037126e24ec3608629083613a438e887f1046239499b890291cb16ec2e486b71265237e0188035071209422cbc63d0b2d235631084209193115c4b048c78d8250da460c62928191f0e0b5817d1be11b7636e87c29177115c0d688df0b7616fc40f88d4916b0c0c78548a78e8a257422b88a70e7e23f2453c73f006200d44288457114e2302457c3632481229e22b8357035a237c037806d002a00d4038807303ba246419b83171dc23be40d581d1130e22ec4c8472b8432406234ac72b0d29227e32393a490971b0c89e472b8b9216fc4c546ff806a00dc9ec85990c4a4dba35bc035006e4ec22cbd3bb0841115e35b85970dfe212c22b9065053a1cac480445790961bfc35b81ad118e115c461484b835a233437f89070d6e165c3218031006a0dac395931f05320944453821b113e22f235bc6b70d7e09544a7472b8b2e18a43218031006e412c1b5888f285620c4274937f0ccd1bfe0d688cd0b2e1bfc42988ad0c52190c48388e90db20dac46446ff806200d4111924486cb0d944784597916a1bfc4ab88ad0b2e06b40188035119a0d94425891c8b2f18d40d68035006e1cac31688cd129e165c45785bb12a2411c447883d2192241a395c8e9006200d436088e50e56222c3ab871d09d24e7c80448e5835a1b3436a895d0e862334495894912a23e7c852857b0caa24749ac89448dff22d437f88e491e3086489f46ff806600c401a885105e61bfc45148e5916a00cc01a891105e61bfe19686fe916b239445a468386aa1a0a472c00f035a233412a894f0d7e214c832891c91931b04a1648b5919206b44748fa710f23e1c4ae88b5119923263a28956917718cc457472b835a4fec395864f119122d63669422913f00cc01a90b5113d22be01a8037115d214e00790b88dff003c0198031006a1bfc10d8fb5114e214449246ff806200d459d885111791a3e30784208b37190c1b691168b273efc7c3850b0d1d115e36c8456849f190c33241df807a2aea0d6c1ad10a6093c037806d006a00dc0388073120e253c2c986c50dfe255c2cc859b1f9a18a432185bb0c0e183c31d88ad03be23a47d383570d822204a1f883106b641aa0efd0bb10a506b60d681df117613a488a41ad849e241c45a89071176222c3e981ad049e415c7d3891d22b623a245ac6d911ca22d439448e59292141c49548bb90f23e1c12789070db222ec1b6872a9177093c45ac64f1255214e127895d0d7206b44298907043624748ad88e91f4e0d5c0d58317058a490a429c94f117622d443c8f8710fe208c3e08853049e257435c8035006e23942cc85970d321a7c30386330d9a241c4a888e912ae16cc18b82c5284a072c37984f7061a1284083847309322502472c8bb116a21fc411895d0b76241c99b88e8917700d401b88f1129d22d60d6863112ba1ae401a80371f4e1c7c1aa88bb11e206b47d388e890a706b4318824f12ba1ae43668033006a214c446888b10461d5c7d3871f06aa22ec45a86f106220bcc4744853835a18c4127895d0d7200d401b904710a63e9c38f835511762394478c6392421239612781ad1f4e0db447248bb91e2456c490485392ba214c45a894e90a7093c4ae86cd282e214a45ac035006e16ec2e285970c66255a429c87f1046220441e824f12ba411c35c86cd0de2214c1808902835b06b445641df806600c40ef42df862e0b1416f42b3807a0aca427c1ab24791a562e2897c8c0708e476e45e98c521c8a2e5d0670c061a522d7c17902e238022d6cd8b02ea353228ece51233e37da127c24f0e7a2582127c961069a093a12ac63927b1093e4ae873f12ae1ae412788791f7e247448381ad229e22b2127c033006250dc2748158849b18b431888b283bf06540ad41ad855a4e6a0cfc51d0a3e24ba025c5170a3e24c2002c03f007648347068d63000a012c0ef8d27049a18d431c8fed033e3814724824f1c3608dc45d88b5035a160c721840f1c79093e069940a849b18f400241df809600ec96e8d62833f080c1f385ad0bd1012e717803f1c1a00ec6b182791c36012c002803f1c1a08c411a8e050c723fb2025c03b1ac600fc70682791c360974000805124b2474c69340058076) (ReplayFast.packedGroup 6 0x126e374849a95c70c6c18581210de52b866f28e5102ca35ba342c68502ee05840b98d4c8d0b14740af815d1aad16be2d685af02ba058c6b145ad8d0a16bc2d646859ace37740bf8e588ca718c410a83f70ca61a14424881b11020ae434391828d0b1a44342900a95b7036489d46db86aa085c31886db0679115e1fd8fe4827b04f406f84568c77087c2bc863b0c45071635881c48d07085c3414ac3842e0d547dd47dba2da412a2efd12122ee1f6c2ef83ed06560ada124c249157706740e04ab980564b1a55bc3f123b12ace13c8c8e8b5f057c2d74ab180f650ca536cd6b1c9605946ef41a183420782083c1071cae05740b28d7489630f6c2584a6b81a60202534c8250a991c0e0238203010119067dc943a8a1f191c32286411439140e28784fd0a0629a2287ca6d0a1e29aa301c7030c0608d411e8d3c8c07180c6994803815e200a540c36715012a4611e8a838b06278203cc07900fe0b0204dca6713d2026c56b4a8195022ac2280c50b0a012a061af8ade93ef0db41b789f6940f0da41b1836f1521266e50a836d140d0d461a8835f06da28521a8c9f713360d445034a7f8a12141457c44f98a162bda265c4f9099529f66f681651aed29ee7ae8f6d0b063ba2265c4cb0a022d3253bc28521b2188a4cec36f133927e61b789f88f4f1b041a987a694eb0d9c2858147206129c616681c2949b06640f481af23ba074a523c0b7016a007403b81dc880707dc5a144018802100a43dc54f10f61c8a50fc1f91ff5280e18b86d30de526161a689848903120424e48219d220c146f843ad86ba1ada1ccc9b106aa29321b5c3ed07320eb21b0c82106c20dac4fc49e381ce4f9a419c0e525991cb61a9883289a713f4448872d0e5e207426949b58c7644722d4c1f90b512246448888309fa13ac8ca4995853a4e224c8c0a7273e443237ac6f5130d0906315824093170364160498781da4e02120c029005a0902266c0c503d642645404015802a133222ac01508a9261600a8f9a9307005481a4403802a100a12dc01504b50efe00a83be92fb0054a2145e7802a179a4b0c01522d1123600a848c92bb00549d54957802a3ea2225c0150895254600a935e929f00549a24949802a3b624a2c0152641089600a82249283005478b493b802a42121a7c015069d24de00a9272926700547c2492b802a45aa492c01521b90ac600a82b09243005486f42b7802a0ada25cc0150971247600a908c9233005483e4877802a21da48ac01521050fee00a83fa922300548174027802a009a040c0150101243638a94028bfb17dc2fe901f0e39241e00a83ef20f1240e069918a8c5f18bca25490186d22d22036c0c300d91ade16386b691fb0b2c86248f18d663fca280c5350a0123a61f88a028e4b18c4392439b8c2a0e6a472c0e72599237e16580728bd7034c2f54003847a000a0c4c1e9031123661ba8f8a91a7003c89748cd801e48fa17dc00f05f50bde00782f68d97003c3654005807a0012464c5272609231600790f09187003c9c648bb8c72278a459c6bd267922be0079368915b003c7ea48a78d8642da451c36f2889214e35e918c90971b349a84839805e43ea41ac01507e6083484648338eae1f4c16392370bee0cf2416c15f1ac1202637493bc8f4b13ac4a3478782d605f46fd411b81ca046c902404b80960ff43c3475f825604a437946ff88ea0eda37bc049008a118c7e8404b8a5e2594025894c8dbb38fc2168e428c6f05ac0b38d628097012c0248047008618dc0218045126213ac6de8e4702ca05f476983851ed518de31b86dd0d2a0e341c2828d21960db41b788c48dbb010c02285471b72059472146958092010c7668d8b085a3b1a332c5431d9918de02480431ee5175e0cc883885f3003c17c4599890644e2248c13302220454248922a8847109421183e901aa11622cbc23915010cce00a833289b3436405a80b308b2023c32b8ef088af0054936442f805210ba1d0c029018e1d7a1cac07900ee17b21c3c6b9163d0bd635c86c114c90b96061934884ab208c3e086d3062e4cdc18485bb2731093613282631e0d09166cd8d9304c236ba0d5c2ad229a0a340cd901a81372ccc0d586c30c5e0b1c10b8351049a447c41990b7105a20d40928fbf0f4a0d0c1ca824501364792126cb330c5e08c419c896327de0d4410b82c703561b0c317888110fe21e485587a30f763efc7ce823f072a4f74172834307b207dc0928988838b0054356907d209d06b61628317109501ce00782f480e30f5c1d0406f801e0b3c17d406d9fee4b6201bc7d920ee207444284d90bea1c8a01ac25104ae06740e24033802a112c8864031802a011485340158b2e003c00a82c327fd005601a86bf0c5a06b40368031002a230c10c88af002a01b401b835511be228a00ac06d00660d5400a4033806e237c456403180da00dc274806f06aa00cc01888ad02b60e1c9cd406f80da00d486388791f7e01ba00ac06d006a431c43c8fbf00e621fc4118037062201c40d6801503ba1afc37b86d311761bc2039c8a7035a236437b891480df06b448386f7119901b6429891c806f20242cb403590a600d42cb8921001e095201ac59708ae06b4037806d006600c400a8035006e01c403985d7049a44844c3939b03ba2434179885105320d74188832d269e260c40f86470dba25f2126c5d70b2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27325d4c16d02be3a123c0c78117512eb60b381651b5516ae02085aa97572eac0b0815d1c292eae73381671bbd27ce2e489f295ef079c0f18af696e32dd45b8478181921e025d4c781019a03146954ba79b7e05a46b24ba3974605740b18e48974737bc0b48e88974305d46fd4b5f8cc22d7a5ced46928b627825b3c00904a22d9c6468c9f1522315a5cccd8d1c0605f476149ab86060c1c77d451d935614725c8c0f512212e3e0b98e4e96bf2d7c0ae81631c852d5601e8b54971b05b46a547879aba1e1c7194b8981960f745a14b5f9d0a05a46f34685805e032c5af451d8a3a1a146b3817d1bb92e066ef81631c352dfe0ae816702d239fa5bdcd5d0cc235922dec0cd0b792dd60fc81f103ee2dcc7714b7196e22dce0f3928915ed2dc60f981fb1dbd2d7e1ea8b4296bb08d44f04b5b9d2e1984756461383e60b6c3094b5985b2184a5aac03f0076353a5a9c04703fe02025a8c46d22052d3674e8e6902ba385a5a4cb491cce05f46ef4b4982ee05c470a4b478a8215247974b418c1e089c10f834895f700ac9624af583f60aea570cde902ce39ea535c04314d5278e0f68e9093571a14570816b02ce352a4c4c19108b121ee1af8a1090b706e419482f28f031e0406180cb1a751e0669480c71d391de66c287871d75033e02180cf01011ab631486b910b51a6e275887a8c3b0c149874613824a487c19342918456438414845bd817e36122d8c5ed24de02022d5c03b1ab516a611b8a828a0305b40b28e48898b0594693442b82ce35921e7c16502d638ea1a8c57f0c121ac41a482f8801b048c00640978472025a15dc3df25b50a5e37e8112821b4244000809681ff123c08b40e5919a044206bc125244203fa003c123264a26243bd8007250901ee06b807b0a82058c60a407b81ca035c03d85351a222f3406585490a8e346468e83e502760f3c0a892d5184212fc5bd870b0e1e121c6918cb705ca00140948af50ed9039606b807b0a6a03940868d110a923464387835106fe2fd40b38cea821b14d429f85411a161c3c1a882ba81cb035c0728cb70a8232ba072c0e5052e039406b8d110a923464262913917e9039606b812300f61c5438c846d085634442a48d19090e2fd40728cdb259a1dd43c0816702ca04346758ba9060a0de41438c84898b0574610442b8a7e15046858487057705a45f640d781ae0aec627435187ca121c09a84c480f701ec15dc50b15f501ee15d835101ae14d46278d110a8e347403d838319d6058461043cf805600a45e6815116f501ee6888c9d00f632dc38790e880f734141e7804101961aac35181f7025201ec24f8135098e1bac3858d2308562f340a88c21085e2dea215c12903ee032c38a871900563ffc2d4836904ba0de4675407b8252032c0fb8d05079e01043518613093a12fc375870b0e8a01ec09d85b11a462f34330802b1ffe1ed459a81d104ba078c64242bb86a2184c06b87150c161c6429a83eb07e60aec340874b096a1c3c7ee8b410082313c6888cf91a4632dc64e80cb005e04a42d4825d06f20e3a15dc35107e60fac03f80d70e2a1aac29a83890b563f043a5838305760ad43bc89ab0d36182c7d986ad0c3a1c646228c41187a314c61b85390856312c2de85830842309c0a88500935715040b78ce48ef318743058c4f19d610840b592dd175116ae29a80d706a20e2434d860b07e60fac7d983cb00fe18743568fdd168201046278d1119f2348c0658547005e0e4c68e8cb7025207ec03187e1084246fc0a880a718da140617b81c886a3035c35586a30a6a12545a08c4f1a22152468c42978e2e1c5428040d781ae1c5c38a85350996035c5a3853506a20a5c68c85431a3a05340a78c21179a2dec66680e7018e021c04c876d0ef24b341c58cb686a30d4430e860b08390d4630e860b029e108214bc13f2699035e06b838519b632fc0bd8c0881af0a5c5a686ab0d4647f45a387150d5a187c38c853516a20e341a8838507160bdc06b874b0dd616ac29e89e31832300c5d8848705b230447cc842b1355278e3758b4913c605ec5e04b4982f6329a4f1c2d911ca04943be87cf064e079c0c880808b57327465b8c21179a0b640fb88e5024a16aa06bc6ad16a214d435586a323fa2d341c6835107160bdc1c287150c3e184c30587190e8a1a045a980d7263a079c1048253213e2d5465b8c21179a33ac6368b4913c52d5638b871909fa141c5aa4b538d5a0bdc38a861f0c161c6412b909f0a162d4a5aac7ab15fd2d4e5bd8c9d196e30845e68ceb04720b6409287de96a345ec14b43518e2a1a8c309860b0d360d44340874b071612d438943518d561a8c1f983e709290a5e1c682970a6a2d440a7814d0d561a8c24c849f169a1c54356861f0c161c6412b838507160bdc5a9909f0e96142c3758ceb17ea2dec64e8cb7179a0c0c9504297852e2d441c2838b071a1ab417b8b470e2a187c30e86130e322be48e9829316aa14e46758ba9193a4434132835096ab2fc468e817518390a5e30e860b052d2d4e1f285350e8a131a5a8ccdb17c205d46044b4d8d561a8c098813f09312d26181830117ea32140988702968f34442858d1115f71c5c38a883f89fe20fa57cc60b21252bde57b8af903f207ac77e4af995ee3bbc0f78f1295ef07b40fd81f71ded2bd60fd93c68fbf4ed419d877d0fbe0d62478c2d311e1) (ReplayFast.packedGroup 6 0x353e35c8ad49a7b1b349fd4d3b9e9e3d342398e289a6706fc99c4255858a095241bcfc5106e265240fc8370cc50c3640f81cb061934ae2e286ac9a4b03049c14d238dbe0b244324885a0ee22142f44d1d9e6e38e41828f089a3309941338ef4997f076c1464c1f9c9e05d46fa4707997e1c1c7604bf3968a39440c08ddc9497307c0ae8bf2940328045254d138056448c4724d119cea3d0c0b98e2a99572bc42518ae693df32ac4f74cdb80fa336a686cad509462b225c3cbf902ee2e1a685ca5b09462992570cae11caa3af40b98dfc99f333e46858e3502e236b2685c17302ee357a67bccf719de05cc6b1463b8c76087c94c4d0383ee496267ec69d0d4a1c4a67dc0c503ee1daa67accf51d0d33e66b98e7b02fa37a267bc17719dd1dae11c876b0b2d33d67978d471bb63d5c6788f3c99e7466c47246cf81ce1b3a678c8e52336165a65fc707197d33be6d88e7f02e238e2676cf691c8a05cc7434ce7a6f2007c9b14ce59b76057c74346cf85b21b3a205c41300f6102a582cb0502c2430a582ce7f02d635da383cb0516fe37b40b78de48df71c1c37d86b499c7183c30b8680968b05d40bd8df6960b05840ae8e3895c3455c57044c59a5a13146924adf9b6238e40b28ec0951738bc73b815d1d6d13e627c8b450a362c12540c5c91189293e5408a8b15bd272652783571391293e5278355136533867438ed102ba391266dc07508b13336090812d1be5331e094811d1c41330e661924d02a9330e0ab91d3196132fe72c81731c0132c62d68cb10a5132f61f4842494a7294c65e49bf937e0d7c4e74cbda2c62a92529c36d1549272e1b389cb06ae294a65bc6c114cd32c6298928693370a74518487b90f6266a1b0c9f706c2291257ac12d15e932be08f8dfc944b28bc2518a2499571afc3608a60836706cc0394c7186aa0d5c52449f98c6231c24cec36713f20d5c4ce4c9d8d72464a332c6cd24721bc22a3c5470cc9114e2298c9c994f2c542518b3e86631f4c3ab86da865f0cc41974ca3a78601ca64ecf551d6a14fc7ac4665993a199429f85411eed32767678ed30a7a3b2a2a3cca70a8d114e6518c9c889b114c2268080833b0674654c205069119967bd85491efd151e2a386651da1329e29b853b0a723b222a3c5450a8e3de2651c5370a763aca64eceb70a8a3d5a64ccd8b02fa380264bc21b167932562a085471ed5324e649826104ca35a2649cd6f04c63982648c009073e029c37c44d981aa1362642c0c9018634f2640c1f903ee3cfa63fc13b27e92fae1f58bea98fb00241ec83cd1a0d31ee02280430a392bf627f850915f931e63608a5e865f0cbc04047598a9a1d6444846b786c61ada638c62d13c131b62c1878e98c751746284c618c4e495a62fd0d52631314e1408f82989b09cc13f8622973336245cc8e4702ca36f2587c629161e17a2613c1791b012d265a48c2697fb0e4c1e683ba971b1fc41dd4a7d8cbe480a2d6c5af0b5a29f40b48b8c97430a744e74b818cbe4d525afcb5f16e22e045fe8bff0cc22e82625ce8502c23d92622cd551bfd2fb689a8bec94ff142c53f4a7589d629d2620c51520492656315899490ab18a442a41e983d2476a2dec0c90b79260e4648982936b178c4da4c3d8c8e457261dc1bf26e91236010848c8f2703543c94437805a10da07cc02b01f110be061842e8b9713fc2e543bf8dd20efa4aec00f12b925163108944986f33a460f8161189930ae71b8e7d02ea3daa613cd991aa205cc6b547c3a7fa1f0c6a881671af530861b7836713352e660b4816d1ac120fe9fb850b107d10ae5cc83cf08552dce32f8b72983b3a5c0928dca8f4b1e944a64c198e16485260ac69927e51eb659487ad16552dce06a935283eb2dcc0fa4c119c7e39242cf8e0c981f0c0c1808e0a981b0f742e94587a48e161a604c70b2321093e8119027049d300e7b293cd1e4d3006303860f051d2ffe76a8ea10cc23b325fece4b1cb619847294bfb97f6032c0648f2c97f73a840668ecc96b72d6c7534bf5819602f46dc4bf1819202f46ce4bef9e423d6c3308f5297db07f40f282cd00e526d60dd89b4974748d433345018a024e8253bca7710e12e065d18b8096e32dc49914beb87de106a5f4c00916861a141e68cfc97cf493428e4be187fa14aa43bc63d10ed2f660a7938a815b02b4a2b4ba7865a01ca5bac1ed1e0917762ee8de71ae205f473c45dd96ea17746ae4b7582ee05c47194a6d86aa2b42416ca6d105a057c0ae8d50905b35ec0b88df0820f2dd4083882d1cad17760b98daa849b17740404245849a09145ec8f2483bb48940ee48d59d3605cc72545018a022e9a384c60f11a90ffe20d801f07fe1c2251dcbc502a228ea273d0d509cd2f7e7908e9902d2384a5e2c6090c321072538ca7105ed24665e28eb88d1f0d2c48c868f097929c653882f297b3099c7794b918d621abc5c84bd592820bda5e8c73d0e8212725c0ce031daa05d472d4aab8af631346188c3f17a630aca3d8477060a2aaa2d5c03d0b552dd60838dea96bf2e8c5af8b71970205a40ae8e6c83eb2dc45ba8ed703ea3c4a5e6c20d14d509361268244979304a47fe42598c12186c12c4bc59d3219847584bc38c1a45025e0c60728352ee68fb865d28512ede10f911283bb0ddc0ee4bb1803a023c94d49b786aa26da5d7ce1d1e620c1c77c49cd86a6)) (q (ReplayFast.packedGroup 6 0x1334387801305ee01cc004839f0af215fc6488fa10202070c0348910802713342bc857f0c821334004839f20c2001c3858bc50ace182430d82530fd248c43d9870f0aba1334004839f178a1be406d80071f4200545ed82fd0e161fa4830869d03ea159c1f7802f0af64e048e180130422072c1c7873d06b60274823883b111e0f6441e80ad0b4a2d0a320cc91038d15760aa84cd800e00241cf861b0d6218242bf84cd0aba104c12b870f0e16190403983490e8a480a320c0070e16186c30484cd0826095c2ae83ef0d6215e42bf81c718ce2d9c2d48641200640fc27989c90e7a02b404e46418e8a1334209870f000e15fc30d860904ae15e40e392f30aba10e427484a1071e1cf41ad809d14be1c443208a628e23142c04e44cd80120e7c35884cd0e2228ec17b4711899a28f4003871111de029c6d648ef80120e7c3588a3b05f5133651e85790afe133405381c6899b1c3c07e92f300120e7c387869d000e1c2c0fa86090c221a0427486eb071e1cf41ad809d11d2298c004839f2596310c01792eb17921332474c5790af623cc54a88f68e1f1c3c00347e98c3618241298009073e15e466a8c9b1a3e31a49e48b5c8f67518c6124793846a08e45b144cd995a32243308cb885e3048c0948bba812f4bcc52f4007800e1d1c04b8d92800f001c154c009073e2f12003c09719fa1d1c30d86b10c12001c81f82f111d20fc42c784130406082412b84cd00e61ecc27990030e7a275404e82a9015a2f4c6238bf928aa30fc23a8a00815b02b4285879314951ece3a389c88c272e6c3d989d685e3001c07ec009073e28ea003cb6f000e025c67e86b105ee4a9c979861b207e1d1c37580fd07061fa44bd8ccb04b22fe419d8a4881fb025c67e86b105ee4a9c97988050e8e1bac1188a5f01fa2ecc6188613184903f66848009005e09dc5e392ed18ca039c07e877b0eee1e5417881f325ed0bc6178875c800f342404b8cfd0d620bdc95392f30e8e310c62c80f9000e23bc67f40f9988e2ecc07c8bf8800f310c04b80068fd3186c358903f13922efa07cc8eb01f109660b092ec800f31646848009178e001c9764097812e09640ab442f984a51a4a3189e084b3025c4bb825902021fa48bd80ac84b31d1c4bb8c2f20061cf44ea8cc2812f025c4bb8c2f02a24b0412c870d0af20e245b385a90c361ac481f947506fe1cf404e917b0b1a27545eb82a9151a10ba04bc977185e054496082590e1a15e41c48b670b52286c4ce857b0afe0b54080928122f61634004802f0afe15f44ea8bd705522a343ae80ad21221e4402180270106025c5b189f516c931760228daa899b00240178cd1180e36245b68c5d191a31dc1eb8237007e1332633c259001215e46cb4c2f80120e7c30c8609185e1082632cc670a923192617c97700120e7c0a88bc4973b347c2a28d1a8b5300242bc8b6d18ba16a466f497782aa25dc5b7c41302a5267613b8c2f018a2d82217d0af00120e7c308861b0af22e74147899d16de10bc6054977871225da247c48f0229304e96b92e5182536be97d8b6092ef3424308861b0d621824a308c430e1a0cb4a3a837f0e7a4abc95d903f051e02741298977199626744bd49778e8e25dc67f4dad80120e7c304857f040e0d22621c277188603346174dab808602b207ac0f50fd202b2546ca8d0011363e004802f0eba2d0c8488c4317f20ee45b04d89986a04ac6684bbf801233445df90a3180d33fe6cd86eb001200bc82c8b43101e42746234c599b1251340f88c588b1b163467f48059b1e20146234b9b808200ec5cd4d0980120f541eb8d089b374b849744d97984a30d45b08a9118a1364e67e9439240623a26c7c12d025630c26c4d44d191133fe623812117a52f5e01f803d17ad31568e980ac83d707c40f58c5493c707dc4f140f781ee2ca221bc237086d333603580690fa12f6e5ed8c31023e2f4a5edc11d02522f6a40dc6b91035331e0148af4995f04a408f812d1bf92eae5d5817302ce39325d5cdf302c2378246acbab11aa37c2607c0df1fb12e3e6078caf171e37d21e7cdb3079e3b0a03ec07d00fe0cda657c16702c2378a607ceaf1c4e057473945fb8bf62c9a55ac737071d2a361e683d719fd0c9619285c9151a0d9c55a4baf999a331c6578ea895773f9c1e14837957640840e4426584ca20da5d0cc0f175e389c1828efe942b2e8450a47ab8ca209aa283c50709fa1eaa5bac1fb16e9303e5d783030602381a4d5c9ab181e388a276c54509d936166e18dcf060e3752541cf5b1dce3d2c3018a8284cb098413248899dfe3c541318da28e6304b40908e108bc73d44444873086d7178c1b54d758d321a7c24c4485890a43026b9c0d51fb135c629e8e9e9ad33a7c3768ea2999b04ac6664d65887e2afa6b0cf451e621bb47a44d5d9af619846c64d5b805600bc6ec45db896e12d4040424d8bb60932534c6c1285509961328d8e940708240e0499b87b63fea257c3db095d222629f853d1d6121567ab84751c5d20de93e8d96806b18f401a421d843a29a240dc5c5286e40a442a47319ea6152475b46918d7a280a346c99b13d1189e36285e121e511de23884771c59161e31385868d17171441b42b9842a0fdc15c868d0d223e2439842b987ee0ae47db881b0d1622226aac6b9286d354658f821b1539090e315829d042a090a2f1c5e31f01) (ReplayFast.packedGroup 6 0x25e004802f1a4232d415d8d1680bb002497c853f28d5004e0a8800380260e340014013800601f427a86a50d5e186c35885790c121a7402e8257012e0c945b382fb0b521e4c009945f139242a41c592f309fe26c204bc0f900bb053c001c15309ea01f400185790afe46b402e809725e61ac434e86af0d4a42a4a2f82fb000e297c15a83830e7e0d84532809d0a0e33a204bc389000501762bc857f235a0a9c35882fb000e0e24979837d1a4231440b18c22801744b43a54003801200bc30d85790c12025c0568257133a0c9417c8b670b521e4c4f0800307b2017409785830cbe2d8c5da82ab02461ebc08692aa80071e4c6378bcf16fa46ac0f880030246002c55c40ad812e186c0f58097015a184430480f525e6186c30482530d620bdc0038009073e4bbc1be8c9f19be31bc0f98235114107ae7cc8324815b025c3088609015a03d62098680815b01f435284f5000e18441bf87390e95025e003837b147a186c2bc857f012e3e647d840978d620bec03e800706f613d404b92f300fa13d40038a5f015a50bc68740978c3618241298c43000e0024017839f0af215ec34e920105de366c68781eb07ce252c5f492c28127001c1bd407d80fa0e3403e80970b1e1dcc63e861309ea001c21780f50f3a0544402838303ea519411882ad28a2024c15882fd10fa13345b041f589ea025c21780f50d6201cc003879d0ee61a9435784f32006181207ac42f00fa025c2c7877318fa184c00393e30fde19fc979837d03e5024e30c861b0125025e03e838d00120e7c27a807d28be10bc51d82a702a64f8c1c18007012e4f6c35786b101e907ce66f8c51197231bc5e78c2304ee0bc40f98d12812f1fbc9798009073e15e404b81f5199625ec19d825928d2294204bc6b10fde0bdc04b442f871201f2153c0070cf507d69768bf880fb01f40a681f4825f001c2bc857b13c204bc4f989f083eb01f427a800700120e7c0fa879d147507d603e8151133a186c304825728be13d40038009005e15e42bf857d085e03f43b98a8d054e20140fa865f0aaa071c0e18fed05aa04040f389d7004e1d74041909101322ddc5be8af516d1155630d860904ae0024017839f0af22d9c62c85a90f26278480380410d750a9e03e815128be10bc07e8773151a267430d860904ae002401785792582264c17c8b67143616a43c982a70cbe0aac80387af0256424460b859716ed0a9e3b98993151a054427a80070e961cdc15384cd90fa1552217c0070af215ec2f286790c3618240a882570afe15e47d880070af617942dd84e90d621334402807318b210bc01f838f0e7e0d6c04e883b11d22b4445b941f12fd1336003857b0af2182430d815104ae15fc7d882ef07ce264c0f5842f054f45ec2c641eb8afe15e47d882a703d510be684899d001200bc3ae8d8f2122332c6d7946f1825024e00a905f01250be630d860904a600241cf8579085d01f603e84f5099a0be2281c1251a2513360a7813f000e14a451e43258d6215e42bf8325038d0be628186090c22133417c4503800e13d403e81f5028214a42818a3c8a530fbc263450380fa001c27a93db0159133603e84f5000e0fcc8a487d080fb13dc27a945f00fa053c30d860904ae061c27486b10af215ec2bf838b05ee071c9798a5f01f22d9c2d48a3d0872153c41388250eae3e1c266873f013a418c4db8ad0899b15e44f740f98c12001c004839f0c320dec210407d8c12184403e800709ea03e40fa82f996de1a020facab50e9503e60a9841300fa186c35880f905f63e646d640f989ea001c304861128be054c1bf861b255e094c056921b051e4b740fa407d9b3613d400386b106f63424621807d05ee4a9c9798c5901f2297c17c92ed01ce23ac3b1407d800e15ec2bc85e509ea517c39f837f06f6366c358857f00fa0b5417d8fb10f5a08c466582f90a0625ea03ec0070af615e403e82ee83eb07d44e484cd12f5140e3ef825917f113365c3816102d62e0a17ccbc7176507ae0f5891b18ad03e635882f9252a03e200cc0070af215ec95a8018864b36b417b41f5986a301c0af8b948033001c2bc857b270d001e0fa80070032037c1f7856905cb1d1422c421199aa326c6598c8318d22f2c60d82350bad07d6003801901be0b940fa821085cb00642b6800684232adc67e41f58716001a06dc01319b100661548007029e28f2009c0090af234845bc8a9118d5001e003801301b6019400c867f0ace4d4a00cc0130e1e1ac400c80730af215fc8d68a3c8033004c38780070e16036c02382b1009231f4004802f0072011417e8bdb0eba1ddc00c8049008e011435885790af61fbc17c92f311ce23d447c897915ca32e466f8833179d036e003874700260844154800701b604ec38780130d6205440fa8073040a241c51e42b1856207ec0f78c72856332e40f68c8683eb036c003900300261d1c0a881f50423038433f935283eb004c387882f17ae4734003870b215e2f6c17e8c67194a186c358903f0dd60024017839f0af24b2c631876120b21db43e681f50e8a1cf41c18be5013a272c5d5836d064907d65b682e5180d036e0aa8b6f00120e7c5e28009073e186430484210e1e004c3f792f30d620be43a380070e7a0e0c04e84f3015a04d406d84b5056227dc8e98c39172e057c60540db813a140c2948c36815b027c5c840138d62))) (q (q (ReplayFast.packedGroup 6 0x16a437385e513be1cf454f835f05de2c9c1638a5f230e455451482190b96211459287d70cb218120e5c5e513be2a7c39e8b290da60d7c16482ef164e0b1c52f846d02162f44270807d0c02086435c8a2906ea4edc46c8e351646072c2e4830f1c761efc7ed886308de38c2270c73d16520bbc5938aeb09c21f5c304883d0cb21692270ca9f058e297c23685e513be0d7c164894d1f5a2c5c27984e10e6a1842270d06909c2138c1bf846b12b918464a68be110ed182654f91870e7a17944ef82c714be0d7c1778b270fae1f543e091090396236451485cb164a1b94302cc3d18760a643aa45e58e7a2ca454f9187042e1ae459645d7817202d22e5c73d16522a7c1af82c905de2c9c2e290950f8a16a40858b0c8b530b1c52f814713062c5a177d28b0e8a1c9c19c87ac858f461c91b88791f0e0b1c59583670b510b1e8c3923710f23efca068a29058e0bbc4ef914f153d0b1e16382d5230e2c5c0a38c7906a641bc1af8a9e8b83170439e8b2a8b83253419688cd12ba170435984e48b83253419688cd12ba138c00785c105f31b8c17c45c18e4e14c22d4c82915d516964338b24817b02f406584328b4721b499b45978d9a2a04946458f86da40148be456f89ea15ba2c6c50b06ce0d4c2c9872d10f23e922bfc4eb0b95087627e821c820f055c0aa92dd22f6041a166c5710b9221320dac2cd036915f63608fa706ae46722bdc6310e3d15e62de93828423103c20282108adb00cc88080928ad31ae48764561a6fa4dea2aeca0710f5025e35f8b2e80671c1c04b8032895b31c425641b5836a01ca2aacacb144e1adc52e45298da64662283cd51159503e607c8b3a89b30c4442544cd952e2c1c0e88a2088ef34ec23b8854892b1afc598449186de200a001c0030cd512360018836890b000c9eb447180061212205c0030815115e00186fa885f000c62643c9800629da1bec00308ad0a5e00182968523000c148437b80062aca1b0c003130d0d4600186f48693000c248433b80061362192c00312190bf60018d3685f3000c44342f180061232177c0031fbd0ba600190f885cf000c64742bb80064c62158c0030df90abe00182e68553000c17442a7800619ba13bc00324550966001922e84a7000c8fd4213800621c2076c00301d90846001862283eb000c35a41f390b2199a0f8c75f168507ae1b493b883871ae459f41a9822e045400d8075016504be32b82ae824f0db4938411b9b3e36441828d56821b1bc450f86f281fb2ccc4f482131461034e7c1800301a6317a07ccaa5192e2b4a07bc0f71b0e05b40b48d5e81ef44ac76840f58e4e3082056cc1f02c605a46f140338e0e00cc5f98b7f1bc902760018257055a323a04bc16f17e5024e049809702f605bc0c18d66812f024c5828e5902ee362a049c093012e309c728409782c605b46b74093960a3b0203ed3d5115d00ce0b18b4480331b4c571401597624342005c1f701ad002627a8032800f18c43414003802a000c09f8093000e14a403e4003815a0064005800320c2024c00386190af218242bd857d23862aec00480f7013a025a004c0091a362f3c6118d07024e4c5a056c003002a00241cf88fa8033002c0019061012600540038009073e1ac42bc857f19222f1437c8fb128ce22b49798a5f09d62972005c0930016001c0018015027e00241cf80ad098d002e00a800300120e7c5e286f90296006400540db818a1daa00cc003000e163ca33934b0b460824108400b8006347c004839f0df22f1468a80150c3218242bd857d1796002c0938abb1a0219fc00c85c1011a4cea049c195002901765c68752802b0054001800700120e7c2bc86090afe01745e283ef19224b5406d9149098e024c1a4814118a20d44956929514c1036e0018009073e3244830805d178a0fbc00a80070d4a186435786090af615fc2be80db093a452426385bb0692050409a835125e60df455d92750c9a127a06dc007001245242638093026a2f3c5fb8169023634849518d06815b0fbc5e24093800e514a02ec093002a001c2bd80030af2017407b809720c2470c04ec5bf2111025e0018007287a418458f409380060054003857b0af2017407b929d1892345413b812b0ee6340400cc0030012006441c867f03f2326a02ec05d00060054004802f0af218242bd8d1f18a2346c13b8b9d07ae04ac591894b20c2324491880931ff620e423683c91a0d024e2bc857f03ce06a40e18c6e80bb024c03e4015802a159c03e40158e92025c0018009073e3e8400a805c812f001c2bd85790bca14d40048d9b0032346c03e85571a421dcc683839308e2124a03ec003055101760018c5502ad002e003857b0af2179400180191a3d000e001800b00ba001c035856080bb000c4f5800b000e3334024804700d2186c35885790c1215ec2bf805d029a053c81f838d04ae070c17d8b670b521e4c4e488b9240e46e202ec5650015004e032806b08b1002e62e800380fa1a9400984f5000e184400580fd0005002e33f800a8027000c0a68013000601f427a8007001200bc1cf86a50d5e186c2bc86090afe15f44ce8257147a1e7404e805d25820d240e38fed100a079c16a8101004e020c3b98c7d092a275c3ae924d012e1d84848878b01322aac0c5853f16ed017630d860904ae15e417c8b6701b616a43c989e100ba277a04ec01301f1) (ReplayFast.packedGroup 6 0x4ecc2e29393195e1bbc1d582990b7a0e6c1e88521125e226421684031ab90e6e01c8043113624c41d88403085a3632119c53512be418c314888d1046223c418883d0c921b5401c8043008a1ae49d985c527260f04657907f0dde0eac14c85bd088a19c44cd93d30466224a17fc74912b50bbe4ba852112d9059e3a0896482cb24b40b38953009649bc0b282ef0c9e154427b8049008e1d1c3a48b3b122e1b64394888f10620bfc2dd91e1021625b217fc6290c9e4ebc14c8671117e265456188db125208a432d90d285df1d1c4cb4165a4de012402381650b76478417785b682cb13dc937855b0aa6154402480450736126c404845b0c7e259448486b90da61ca444680470086199417f830510ca2e2c0b28c28873749bc024804705de16e41cd861712120edc48f821b12c90ede42f853285df1a9c2d241678e921d1c0b389430096059c1db895b12ca254c024804723c220242dd865b009614842ad853509ee00e40218045112e257c4a388cf0d9a0fdc31486b9015e0dbc177824f2382353421e8600876f49bc292896882cf256c4af864500961d0427b896502ce40b431483c11162223c1ab83550f5223b448f915b232e233a0b3c46d12ca254c0b386a91212086c873891e82cf011c1cd91c48097012c3a08166856725ac2e2896c82cf012c021804502ce16b4111d26f126a019c0328047008601a40358385071a1cf439f828d127e16c449c890511961ae432841678096059c159926f0092010c28482231b6a36e421f873f0cde0ed44c6422380860124022822302ca05f434a838521950ace0248043008a25bc46489670a36088c085890a82cf012c033806b02ce13ec2868967058e1cf42634167809649bc03380490086072c0b383b7056610fc7b78c1912a6167c33d42b3a4f6256a0b3c04b02ce012402284a1092e250a0b3c1cb00860124022822308da059c21f8bd10dfe3dba0b3c1cb12b60124021873b24f60edc251895e809724b4352816700961ac44b2404b92ca250c352892d0a26059c0338049008e01ac163804b09d240ec2638c190dc647848fe845b1f2a1b6436a890e8097012c0b3c6a5125a0fdc0248047008601143578943058e436c250856b12ca225c4af85130d721b3493282230d2a22344458bf5023a057441190370de61bbc26d85bb08c247840b3895308de167c1598f0c8d5f1a9449680430092011428682230d5e2592358d03909d2012a357c51307ee01240218045205a1174445903709b616bc0b8856b0f051a9635281cb09de251a352c535009613cc4a3469d8dee131a345c14d0b591a0e279804a8b3f011c021859f1b2a10b4787467b8092010c7ba8dbf085a3df2337c96b119225ca335c95f0946250a328c5c5008e01140e890f5116a383a326c457202d0ef632283bc8c83360c0b681691ab118ee366925b2519188e2a08d7083eb003c4a081f48c373c8478e853f1d3106ce00e8941065e06ca19ec21706aa221419e42ef8a3e193c05782ee8c3302dc451461397ce0552308c4ff10e918261aa89a6806b4824a0983e9014e480c94788bb0069181632e83752809180609480c9080517d60bd81751c4d17963bc8bad0f0d03d607a855c8bbf38ec0b88db28b973a6c6cc815f1ccd12267378e1f02e2367a13bc277091244e22e3c6c70e3d0b3e2938bd085530b3c17b40eb81d6044c8fa82a8856707b418282b287530fbc19d4337801e081c94b86c5066d0e061288bc1178618ea154c47f05510df61f88702863b173c18e925684471b746b1418f8a923cf205dc5410a7e3ce2050c0c30176362a004cd41209a063c1569309014e088c8e7800906fa3e441c08153020a336c8c083a9004e3e0c050418f85a6439a004c9450446404c8268205014e002427a818f02ad170610a829d187916a632385c5103e3f12234c6d908d1169688c853289c7196c7fc44e1821614a2267c3e9282512ee27f84eb05920864437868709fe13ac0a388751f1e21e43ec871d103a17d4833427784ee4032237c3b10b8e46d21ccc39906ae0d4c4e3443387de47ba11fc6310af6441c11f42c7808a12ea0e5c1cb159a0b1c4ef8f9105722cac0e5837315990b1e21982c714bd10ce0e58acd0572461459542c785aa072c56682b916560dcc11882c71452253454f873f0e7a2c9c594868b219e2c944c28b228573072c56682c714520dbc3289187129a0ae4593843309d20d3c58b85170e5e223c418846f13be088c7cc82990cce10e44a2910c88df0ae42378b2688670ae4593843313be11be54f82c714520a7410a858f15d510ce15c8b2703962b344a68a9f0b3631e435f82cb0bbe2c8a15cc43309d2072c56682c714520dbc3289187129a4c2449b89df162e145c15c8aea886725340e58acd069e2c5c28b87270866297c165846f111e25340e58acd069e2c5c1638a29230e4c244ef82150a5e2bac9b680af174a4efa237c2c7145219447e48a9e886725340e58acd069e2c5c28b82c714524c249a089de85df10cc4009072858f072c1a68acc83970bbc5938a9f03962cac3218ac313be45540e58b2b05de2c9c54f904911161d5c3e9864306721eb456189df111e0b1c52f8a29043221142378b23222a41b427484cf0b822c5a237c1cb16560bbc5938a9f2092223c41e864306721eb456189df058e297c8bb8d330b76484a0e5c1cb161a)) (q (ReplayFast.packedGroup 6 0x297454e83690e7e2c8469e888b0eae460c2748cc30396137c9cb83ae859b06ac513857b10f23e1c54e904b0e7e2c8212ac9dd04aa1d0c16682cb0356289c39d8ba716422a740fe85d9075f2c6c8d28ae8859b29747d388791f0e1cec1fa8b2084ab2c743a382cd08862c720d5c1ab22b62c8439f874104aa2c720d5c37122b61c640d5915b06e21c6431883ae89bf14d41cf8acb22b6289c16584510d9a16ec2868b1b09be0fd2286d15b144e1f6c54e44dba2b6289c165800f22ca102c03e8373153a2c2c0858b210ee2136c57444df911e20c44ee85bb09be265458e44df8b76175458c89f91189136e057853326da358a21ad15b144e0a7410a858f15d10ebe5748a9d14ba1b0428f934706ae06ae4ee82ad0356474c1c0425586e644c41668b1f039618a452e8ae9087e142412a834d144d095654e864504ba02bc1b485a916364c9c12a83af0ffe10d2221c4db16420dcc22186e702d1110e39e8b1f06e6456c5138bd108862c2c54e915306d2456226dc45113ba456c513829d042a0fd41b7888f0f52450c57442cd94ba1b0439e8b2107ea222c3ab8fa7286e14344ee4219a2aa18a426f821909d213d438e81cb110220c41668225163217e457442cd867218a42aa4219814e144c8aa8a270432191c19c8629014e18f40e5850d09b60b3458c82250aa9144e0ca81568a1b13a431481cb0c7a029c8b891551596289c1cf82190c8e2c8426d88c114ba1cf41128b1f16320b362e1924b0599137e35f86c11632089452e44db887e2ba21fac4df03950e7e0e583670b1a142c52e839f0b26136c43c8b191f46222c3e986db044a27721cfc1cb0b1a29741aa89dd044a072c1aa89dd09be223c855888b0eae2c642b886bf0c5a44542749155014e18f4513944f07ea05640ab910d084a04dc1cf83e90b120adc3e444dfa6622a7226dc5930e9d131e35e86cd226d12ee6428ea1018a34b225cc5490a7a2ffa109c6170c1e035410944a7826a115214bc135052d07d62a885630aca157c2b74013802607d20d9c013036500d600980348013004c004413d802604f21b5c01306d50936009824c8937004c2ed432f80260cba226c013089911de009927888df004c5ea446180261a3a0e2c0130389115600989068897004c41a444580261152200c013080110f6009897c885b004c2f3440b80262582201c013126d0fee00989568783004c22543b7802625421dac013129d0ece0098944844b004c11243b1802625021cdc01312750d3e009834e8667004c49942e5802624aa163c01312490ae60098920856f004c15b42b3802612e2111c0131239067e0098914831f004c1fd40278026009a040c01301010616009833282d3004c47e41678816094c2a340bb968e3caa035cb471e59019e05d818f1e7501960328f690a923d92032c53f0da1012e7b18c951d7d0126164833c808f18ac2e040459d42188c74e4043a4c64c6a01cc17d1bd9005e0b48d80802700e400b801300ca01ac493891304361d1c59d4017833e005c0218047009610e4009806702ce1b5c314818505320a341b880490c861ca44478831075616ec9078065008a159c2ab874708ee0e6c2e28c110216245a0cfd155002d06163218ba280730d3400bc0650096113c00981670dae019c03281950096005c0218045033e227446b89390aae1d1c8168b3b111a1ae44118619225216bc057837f0706129c6ce8da1030a004c0b386d700ce019429a803900861d7c5f88402833f004c3148643009610e403381670dae414c44788310cc6199c0328747044624fc46585c5053a067c49a422380ca1d1c0258557002618a4321843900ce059c36b9053111e20c433185bb0cce0a6441e88cf053a067c111898f11720f042e4904d130245dc491422382ce019c0248043076a192c1318db4833f012c00986290c8610e403381670dae414c44788310cc616ec02480470b6a185c00986290c86012c21c806702ce1b5c829888f1062199c14c8f991161059e0338065032a067c009804b087201240238017008601142ab87490e8e44a44b5896d0c8618a4a12892f111e20c433185bb0dda0acc6a9896906fe483c30c88d080d7012c227806480cf067c0b3406580ca012c03582e500ce004c393819f0a61019e0cf81cb0cd6019c02584df0026010c022850b01ee39146dd838502fa3da20cfc04b033e01240228223092e019c035869d058e0ae400942c78096019403584590026142c1638827104a40dc7c390630762195440443b192e224d4275885c858f012c009850b009201141118497094210e43d2854a8447012c0cf80130e4e48cc297419f8ace155c1634167833e004e009896482cb0d7425d40138e821cfc009804a80d34c1c8ef81888097012c0b3873d12bd012e034804b02ca1bac3a587370396256c021804518f6088c21f85dc873729b445c416580d2012c39f816485ff13cc29742ef8a5e08ce919853082cf012c03481658d0614ba034c04b02ca059c17f806909ee18a4831888d1046223c418883d0ab6154c29a80390086011411986b910ce16849d985c5272622541d98caf20fe15e41d542338e8e257a034c04b02ca059c3a382ff0ab6154c2a884f7046601a40b2859d0096059c3a3806b05fe197c2f6862909ee418c4468823111e20c441e86d50ab6154c29a80390086011417786b90b42) (ReplayFast.packedGroup 6 0xcea008c095199200c45ee803d0aee15d460280e900222dac01480c7010e1d343b49348802300440a58bbc802330140188bdd007a03ac2bb80e9005615d4008808b1726020c99d405d8aea15c402e8063199e0f5c1d1406380ba15d42b883a301b233241f78085186604fc06f808103ce02a45de83d9079a018c66e8cc50f3604f48f88791194206c462d40d98aea15c402e83d5074502a602e85750ae202a466e83d90745030e40987a0815301742ba8571074604ec2bb857100c20f541e68cc9198a0ccc64580851866018c06f879b23e21e4462d81af046e137a02ec05d012b30cc042c03117ba0574602406f8e7a1272031c03117ba15cc1eb83d507b20f346678cc919ba331409f80df06fa04f48f88c75194207a462d405d8fc21dfc0188bdd00ba074c5de405d8fca00bc0188bdd007a15dc2ba814b16d6301404380e90e9900c6054805d180a039c0188cc101d615cc8d1846d00c61fcc5fe8cc5090e333c90582da80c700c4660879902310176619805d199e1664602816319ad01768bd8bbd006233041eb85070fc21dfc9928c048063018c664805d006230cc2a48541199e166466b4031980a45ec5de803119162d5c09891a3224e008c010801b01e2021466e806f01863284237879521161dec04a4085a34611b4098805d22f62ef401580311916018c66480cd0aea15cc2b881f907ba198409185d1199e210429e87f119ae0eec2478cc480bb45ec0318cc90062322c2b9857100ba04c48d1912701e202144158795018633740fc83dd0cc21742061c01b0042008c5de8b5700de328423781f70362422c62d408580ba449c078801b0042008c8d18131180a45ec5de8b570ef6021466e806f194211bc8458095a626316a037c46708ae193403782af0dd247ca042c80f00ba468c236917b177a00ac0188c8b00c6332406680eb03f20f7409184ab199d01760188c8b01d630cc02e878d0a3101760318cc90aea1fdc02e91390b3211b42438cd705da331202ec7f722f62ef4619802b00c633240188c8b01d615d42b98ccf07b60214662805d077632842369266810b018c6648ccf07b645ec5a88ccf177a4c2c6024063a2f61044206815880bb07dc064804107a2017482c846d0ef6045c07180fa80bb15d42b983d100b900c603183e9006232840428c330262252419981e7040a337462d8095199e14344218791036202a68bd8bbc812b04c45ab809502260ac4995408580c602149268bbd08222dac0548c04810b018c0188ca107d2025466780850a8a1034669409581c204d4253833316a6079c1028cdd18ea037462d4031841600c2042c06308da021406183df19ba0ccc0878094818703ac255409580c62d5c1e88cc501fe0e5c2d38cd7081e05b420282fd17250216250846d01d6425c3c5808500b6062a042c18700c60364061841116d5018e0318085012a11b46198cc9199e15241ed80cb01b3333c61980eb101902560318c33012a2e4c0af8c04812b02545b58063186602342f58cbb02c2301204ad24d00c602540a9408580c630cc1c48ca119922d5c09a83eb010a33745e68b9301b2044c12c84c281b3120c1e94085826a032c07585770aea07ec1ee811d18b608140408a6b01b22e4c5b5803b0052485c04281230e9a038c089411d83f600b4091924d180a2ef43f581b080c70e246508063199e0fac2258223074a33745ba820518ea316c89c80dd805a15cc2b8811d02461e5c3fc406381ba04c41c48ca1199203ac2bb857307b60f845a9808118ea079c1068205007e337462d850d005a210440987e700c61d9c1d080c103aa2dac5c9825d25790f861ed81310aea15cc1f683e119ba3314286935d108100c61f480e100610b6e1eb8506836315dc2b882db036114362b985710dda07ec1ef85d28a0f15d42b883a287a705b466b43a583fe088a091c487198a0104075811d07a61fea08ec5750ae611b42438cc507a60eea08cc5750ae20e92075c507186604745ee8123177a04a4650812b199e04645ab80ea8a0f0e2c6508125023e2ef48bd8bdc89bf052c5b544db9bae37240b98dc688871cf4298439fa2f6052c28e41c599de06b60d6817902ea355a0d6cd6f02fe379207ecb33013703f456b862d0b02026c2b8839f10ae2bca07eca67001227a41ab87190d8616042b88aa9058a110c31a84db15e60fdc3a28b3f0d9616fc0d686d316721ef43dc87650caa03f422d845d038a1a5c58a44db858a0d5c42788a709d60c5c5958743167d110e59e8a67001227a4867834d1461004600892de886b1444580430f82ba0c3a110c2211bf10f2623a8f5e875f45ec0a9439fa2aa28c21c3c65f00690c367b28c951d81019e0338ea91d4e14f4755410581da0412166c0d5079109561b38006843326f410d89e683572a7412a8b2103562b2c39e873f163e0e1c58e86290432289c7c689dd0c7a181210cc62903562b2c164835d0b8e0d5410c89dc84ab06ac565839f0e8e141a0d5d1710356289c4ee82150c62095458f82cd163a191c14e83af14ba0d5c7d386ad1a5622042dd85cf0b9a2c6c3d1883126ee199c0638a9d1f4e21e47c3887f0f8206ac51386d3058a0c5c825857d1642077c18643af953a10d48c28b20859b277412a8387059a0d5c52e81ab07ea0ebc26d8bec87eb0e148b243af93ba095458f87490356289c1c382cd06ae)))) (q (q (q (ReplayFast.packedGroup 6 0x2c05c805700b2092c85e405980ae00940158d8b017e3a8400580031daa3a340c4879b0f22016c7628583238e4c1c1188adb0605015e0158d8b017e19fc75040258056362c05f8ea1056a015c755802504ba00ac6c580bf1d4210e402c80b900d209fc760830103b21d9c3e380711da20c849a94071800646a476a40698056362c05f8ea1189e002c02b802504ba000c02d8ec500d208145a0825280d3000c76a8e8d060631b202dc4110015015e0158d8b017e0e2475040258056362c05f8ea10006015c05c859d249e0f8c038860709c609fc32b83c3078e3f647628ec1004a0e44236853500c601a41cd805a80d309746c580bf1d420ab476280031daa32a474685831d1a0c0c03440718056362c05f8ea10b3a000c92790010016313c1f18ed50172104412984151d8a089c13982471d8246b474685831542018e18081391d56082c040405b89263b42015d1d30017002c27a8156801734b4050800b0976313c31e80d2801734b40638ecd097619fc69680a10016031c7668c4f0c1a12ec30a837b1d26000c6b983fd0b6a493c20391c31da5002e69680c71d9a028425d80b9189e002c01592030581002e69680c71d9a028425d8c4f04ba09e4140827505763a4c1538d2d0142031c7668d731d8e12ec0018ed5189e084431c8ec50726002c1f78ed100e21fb43cf921d032e06649e78e8c801734b40638ecd251e12ea001c16701ae000c94884ba80070b740b38c4f00063b040058ea1017e362c14292dc801710247918415085d000e0b380d72522059c75080bf1b1602347e381670cf2059c1f88ea1017e362c02b82dd06b6097403180cf189e066c74981390172035c20480030c2e1044762805b1ae63b1c21383930b020e8c3f6879f031246f4746859d0412002c2f6832f1d55000e1f8800308b1066e144820c8017033c750835b189e082416a81031b9a002c1808e93033608361418252841349fc124905119b5035e16e816700ae016c02c80b9189e14d406b8ea1097602fc6c584111d8a4b7412e82851d82018c10686eb05663b4484e870d10163aac3cc8811074e0b54181858124a9018e7608203041e08247498eab1d1a0c0c031428585160a1412943039d1a3aac16b8eb6841b035c25d8ea1017e362c0b3841125ba0974762844f07e2016c02c8c4f019e17b42f7859d0cb6160412982831d2604e40ec879b0f320e9a09cc307060238040998eaa81af0b740b3805700b6016479183330cfa09743a391f91e32035c2c0859d1a5a028413c827d1d263b041c48eab1d6e0c040ec879b0ece1e643e38a7902723a348f483a71d89035e0b382dd08123c8c12e820d06660fc402c80b9189e47e478c85810b3a196c1818e93060a162c217848d1d820b540e981031d56373418080d6860b3a343c781391d6d0c0e7918f190cb609c6138825285bb0b7405080a71a590b7616e91d309750b7615685d682cf0bec5fd82dd05023b340638d2d189e09d415a83030ade059c0e54303841a313c604863901a50b7676680c71a5a4b7417d413985ba0b5c6e681391d550bee5fa8ecd0182362a035c06b1d410b361b68367150d026e4f0809b13d909867408e790cc2399a0a0cc931cbe099c6b5413b98963b32017c3f50e9219cc33c867f0cda456c39f814102760b2c16a871919860984469807324ea0b3492681fd16aa0bec29984cb081a104c25d802e85f710b43a4873f028214c2130c32b065211320e9c32b065202020a0c2cb207e45941c28141089a08a48b2874903a60ca4469917b24661c142d642079a3236541308d9c82830cac08188d282770b2c09d8faf059604ec17b814105f6081c222413b82761d1421942fd8b923182178c87f111a3e4a176c65f19b50b7e2a181ca835b08ac14882e9052505ee0d68181030605ec6a542db846249fa12bcc931ccd087e10f82570c160e0215eca5715262bbc5348af285631b847e7425b83a22cd2017c50101ee354c57a825b005e190212dc50101ee331c262419f8c6a1082025c2b10e9204ec0cf82bd057e0ad43a2838d07061cfc33a849d039604ec22a825b05b61884177804b01ea23c47cb404b80960c3429c853b1d750b6e1f5813b08aa1072158c13b02a21d240cf83eb057a11541c6873f0c6a10841fe852f055f45ec2d6406580ca3af48d88ec085531f741ac4259824a1ed210bc21706aa13fc0a383350afe0d0c40e868911061c92111c33510f220542bf42198b724cd42d942138432270a0fdcf091e4e098c6d841e982be39da091c0a70245075635e82de83a7187c10941b38ab2303a0d8c251150506be00d82f0827b1c041a8413182620d5c1a989ba8263182452041238c7a063c65e910c823b28141ab89a48233361408c8dd1060a371208cc30306023702070c9ab01c104561b783691579044e1a582d3224d043e8bd82a9224d03ee07d8e2f1cee05cc7a340fb8bea39cc0c08de281df044408a846701e20c92075c0a704a2264436483e9056d03a613c8f8281c71a8c355849881c33c1c4d58e37060a3cd206ec3f30e05036604683fe81530f8c19d409589361b8c60a849f06c211940d982c6810b03bc41f4083a38e477c90e406d831e4f2a031c30114f20f140c4405d846e01b2018c2090b223faa015d301054d0046602805d198200441f4803117ba2d5c0ae8c3302ea05c466b8b930ab2) (ReplayFast.packedGroup 6 0x29c40e486030362026c09689c880df065403741a5938a0d4c4d7415d89ee10b4265412d8a1648c41cc854d025a209c1b389cb0eae231c4d4412d89fa1d6208bcbd923010456282881681cb054c209815481971d7c5c440c3a13e086c09840bb86ae2732050d3030165017e51a90fd1441011e023829d145d011e023865f00be02260fa874a80bf197c02f8089018602841c480bb018f4b740ab40bb813208c455880e50a3901ae0f6806a8143030c044805f008e02841c7802525ba02ec1ab82eb14c9030e023865f032a1d2a044c3850706011c1bc805f06fe02248bd88d301330d5c5324089808e197c3a5837f00be022474b8df116e2155c2a98e9d1d3e0f6c04c92dd1059026608f803d0f0234a4014823d1d1607f474889e3211d02265b8837f008e197c3a585570aa62ebc5a680470cbe1d2c2a980891c3205747354089808e197c3a585350196062c3c590970961017e02380a10cbe030c04c874b0aae154c2ad837f070614d478d8f1d1e22017c74c80cb025a062c3c587cb212e12bc23681171c26042c55e8a0f01120c8a061cf15071a3e0c7578da302be39ca050d16f022a28fa04cc3850706399474c4089842a191c14e862b1f4e1b048678881047e4fe43d48831034a069c36a8269132a199c60680c303ad011e517804701120284063829d01322a9a063c215053a18ac32c8aa706ba227c80840a186aa011a044c04706aa1b940238a2f053a1d04594808901331cac59b4089952e191c21f80a1161d011e5178205040e02640dd808902d2299454b8fa711021ea402381eb160d02661038ac481130814044916514c90226102913117a22c4c51782150c8e0a743a08b290c563e9c3608357219e220411f80110f4620c401681a71092090c4ca86670112031c04c83dd0eda1fd4606859d03ca24f42668761094a3c02103ca2f053a08143a08b290c560ef442c875715aa45947d38a64840b0dcc1c187410e6e0e145948a2f053a08141aa8ad4840b186c02f900d17bd011e41886590c560a7402383690e822ca41de8a9683ff142c7d541fba49243aa012c5cb004a392c2e5802502ee35ea0edc4eb035507660c78f9683770dcc354834a835b3c1c1a08f08833b14bc049419ba88e10f20ccca6f06a60d5c56e800913d9065e8989033097a0d2c30b822f05a60efa0a5cafd1696145458140ed829a052c0768196827b1b9c89291a081db45ec0c8870b0e0204dc25a80950dc605340a5849f08362be41ff9283027a03b41fd419798fe106a09bc195026d05fe7938e7f1e6e33ec6a14137826e052c0a68beb097d01862758216801b018416c8b590952003200bc17f002d063e11491128313154c5cf4185832a05520bcc03b1a49059e2ee8b490cc2059c0bc8d7902e62dea0bcc17d02ee37ba0b3cb490bba19842ef8260815b02b454540c5818a426a013c2d3004d024e04991d3075e00ca0a0d1d318a62f0206fc5090a162a6206ec13f01b900d606f8a67006a018e3a081ca806b292406f8a67006a1b9c031873f224a298c4fe808d288206aa031ca6501be299c01a86b90a4e297452b905d0e7e298a01aca6514861b4c52480df14ce1ae452d806303561d0483a89ad0e7e00d209cce451ed20e14926926707061ccc7688ce525fa33d206fca650892290a06bc4eb286e220441888010c5213ec21f900b04be451205dc0bb01ae34e411a8d3081af08f411c8eda81773b9478a82371a7d025623d847f012a02ec06b83850e7a03d40e240d78d661a7c37182b9070a3e5a05dd1a1012b12d425b8081012a474c1c680bb070a32fa04ac47f08fa11ec35584b5071a037c06b80bb003a025206fc4b5096e0e3404080df003a076c05983850519037e23184b3096e11ec3719125107e12d41c693e50d6605347d784e9221e11fc23386ab08b606140c384a1058e02ec0c780df06760ba414884210516195c1b5813917422fbc552413993920e64098909f0db2087206fc38d0c72105c0e3860313c2026c60c8385036229ec1b6813081af12d406884b308fe1a7c35986ab08e211ec06b8095812a056206bc33b07fd02ee163838504560a4c30a905a80d700f408f861c808b0114035853f0175034e32e81ac817f29fc27c40b98282095a050c62909d613a41b181ab01420d94554876f0e7a2f4454d8aa70a0a128c9d640a189d20d5404189bc811b13ac0a384ff0c2221e4a1b86870d1245d426a40838c7a029c0ab8159031a0e340c880eb0ce22f0c21283e9010206e40dd930c80f3034427340378e421c8c34386890bee00dc1a1407187e2037c040406385920d7c03140698e5a1efc294406388ba17fc21a845d1031016e9d1863d014e0f04110847680b309944444057a73a184a021c629008500e610381fa805733dc0e280391aed00960b581611ad5002e0058d6d1ce205b4726400b801635f40b18da08017057c0bc8eaa8007000c01582fa80070b7402b80031d26002c62780251b1602fc75081ff131609ec138402580063a4c00580b9189e02340cd80b0800700ac6c580bf1d4219fc02c8c4f0006002c0158d8b017e3a84012805b1d1a066476a80b900d23b04133806307c60fa403c8ec71d8a08c404140698056362c05f83831d4101660158d8b017e3a8402c826707063b0202dc24b040a10244c582a70cee10440ce4059804a00ac6c580bf1d42)) (q (ReplayFast.packedGroup 6 0x12e418866707ba1ea413687a3042a09044238807008e073402540078c86001c4cf404b819630b474b8849063610a40bc40218cbe008200cc04b0031026e32f809a8267420400c412f825e0062017c02f003104b60cf80188257197c15e411b8cbe06ca08cc65f1ae503e632f898881e7338c00c40f1889a0062074c65f1561036e32f842281ab197c1ca40d38cbe30ea061d315003102f6428801881731d1400c40b78c660062058c73f003102663a4801880bf1a0400c40518e7e0082002c0051379010e27584d280430dcc3a081bb00a2100c2958169003200841bb805100c61cf41b987410a56017c0cb850f0c521ae402189fb143a28642e284eb0e3a1d5c2d18a0880871ae4021905d1465010e21f881b0b8a13ac021800913420d5c4ff405186e6014202fc05f14c9025e02389a2804f0b440134091a3a6087a012c42b079d00861b9802104ba0e347c8834b097a2ac4169861702221c6425e851d0c1e0b9a010c373012209740c89105022644c400c87410042077487f807f08b2059a010c019004a0a74048837304ba06448828113209a26f41c580b906d2046c0b8802081230dcc048809703761ce430b81fb071d025e0488719071e0d24350834a8123147439e825d220a4594481408f8e0209da012c373004902260af81631b39009604480250112097446a81d9016a1a8403a80ee8113097404480d1220902260898b4880f70ce406140778a3e124200bc181002d019e38a80d2808b04ac276401980322cf4022874100ce13ac0e5406780ce1cf403b83730e820d34047406780322cf4569804500f601140a38067006e21e440a8fbf09ae15fc3a08b0280cf02243a0806706aa0d4c0e58a6313ca011427f84eb044a45545978a2d215a497a033c019167a019c022807b89d6018a033c07b01122b4c3a0873d06e6023c9f48a6306ae019a047caa5226228b41b4808f166a47dc9938197068212042fd8f66811f2a941b4859d03a207940d6408980322cf203dc019008a14545848077808a13243a0814a80d3145c260911080332a9400c8a63008a145c3ad87a711162b4c3ab917280cf00244f24019954a011428b801903961d6c2758a75111a222c56987c10eae0b2c8ad9225207e439c92f8a2d0402185c4f28b2f23061a248a882e5270a2c444808b3480331c9c3a380f922b628b416591511676065429a895512b22a941b680450a2e1d6c447888d11161ea440087c110462bbc8b883f70c9e4db44f29227015e08546208693170a2e940c4826b07a2006405e829b1685017631c81b703350116033805d008a1d0407c405d80ce072c02e85fb093a2c4459d8aa50216141402280f915a60d7c0348a63027201f4334406780ce011602281aa80cf1cf43a38aa514a606ac02e8b1115a62cf40e586df05921e9c9988a63111a222c3e08757066244244f28067276e34cc12d8a2c80cf025c5978571222a2194274845b10c1017691981aa803f02dc523801f0431013602e804d1b5205ac7a3405d9d5e35fc0c18eb680a306ec871404b809613cc3a4873f07060e340ce404b8c6a19fca2382b5057e02c43a481cb071a01442a3804b02a9014639f87490a5e1cfc1c687492466330a027c1cb240e0d54686404d82de5072011c099004501161a783410859010616c940e801b0b640068afa807f1ae425484eb09fe1c742b4888307ba4072011c9cd14c9008670482631aad006e1c58f36802747dc37393f0800b0db41b489a4800300fc523803f050e097407491d3000a000402881a900263c9c6a183451e8d004e002803f050e013c00991270111004e002917b007e0a1c141825d009e010425080e923a600040118021003603c407980b326763e5c03b80d503c215bc09d91f70dd2293c022854900ce01ec696804d1a06004c16d404f8082128401f80e923a600140278051026643ac933917b148e008c010801b01e20a0c143928101664cec7cb91f70dd203547de856f02764dac02e8a4f008a152425c8d2d1cb2036c2f1405d804233ac7938d431cfe3b0403281af00ba0cdc7744041811e00fc07491d3000a00040288041148e097404887e31e5e351c08c88e31dd90466002804100a2000401f91d301d2023c523825d01221f8c7978d4724fe08c492c40919e52351492c8231046e49fc775408f807e03a48e980050082003c523825d011e341413b8f70811f001400080510fc63cbc6a383451ead022613c838e807f00fc00280b7016a006c93040538cbe022201fc041007e3c348e9805302324cec00f808f01220e34600828f2452138c14a8420823300fc74980531e1205847314053807e09f477a91d31a6a398c12e80510b0a08e401f8f02809b013402780531a5a3a8486684371d19045e35c90748137072c2fd8aa715262a6c1898aa280df065409f84bf071a06541f783e507d60fcc1e5806f070a04dc1c5809b022e097489c91d30b5602fc2988d5b02ce17745a484db19ee033464082591ce1045e04d8195093a0e2c1c283ef0e8a0f941f583f3026e4b740969139071a1bac03f8167022e2bdc0f18aa502322e841b68b59091104b604d92dd032a12741c2838d07de1d141f9806f0259045e08b93c4825b468c0b38b3c81370e2c1c28195093a061c250838d026e01bc1f983ef07d61d1404d84f302b1026e03f852b0996189c23087091f32) (ReplayFast.packedGroup 6 0x2141ba8092810b3e0c05a905f01aa2d7a03cc07901522e640da83b70109007e02b808900fa1cf45e880510042196437291f7224a0e0c005801f00f2034c128405f80ae022439e807d17a2014401082f705e61aa4892815500be196400f80d300f1017e02b808900a20bdc359873d039613a4a0c805e81134fb439e8063010f00840468089010d014601080510e821cf404381cb011a02260d586b920ba2afa02fc021011a3434043932915a101663a0873d010e008404440518e6e015c293873d00fa0b3c028801d0042023c0c8838d0122013c02c8a7d023633e400ac0510e2a4684059865d027642fc00a40599ec2016402f409180a2482426780f8811f015c02885270e7a01f41678021011e013c570408f80ae149c03e8715014e14745db81410c7a027202bc08f00ae01441c340578e7a021c0318535011e015c01086eb01131ae404680891425023e01084ac80a73d14716817d1b4d00ce5e8808f0066154c296403380de00cc5e89139070616b48e9815700a607d43858b7316bd00ce89c806f0065023e047806f17a21c5c04880b7052e32c205bc08f1f8602440378bd10ac21c2c2988b7300660e0c5af4091893a023e2a984ee8117055c0aa917b024902260d581cb01ae2afa03fc6a90d66100427240718c8e18a414e833103e500de0a384eb044600da02fce41234606a47418ec902be36da02cc1731d05015e32e8375055a02448a640518a4613ba020c1c7140602dc02f403f94fa01c201dc03b049a080c7e781a1174d00ee38982b11945005e1bf8016803b4fb40e580b1087e4464235928709ba10e41fe873717a21cf465580570e6e449c1c68cf9267646848e980db003a0364600841b083e01fc1f690bf03c10036013837f11a5002e96e82ae800701a40138371018e4b740018dcd01c63522001c027018e0dc496e80690706000c75080891cd9000e013837f018e03a41b892dd00d2001402887190672002c08f81f7244a10b40aa85ad09d207d400680031b16396401d88e501ce022c02085030eea1df415487850f9e08ec0a483270da6327401f8a72801b13a40fb80c901da04fc02c800d046a339472e808f22920702076c0c903ee239407380410efa1ddc15487cf0f1208ec193818b0da6327447f8a6f007e140a074c02706e24b74034814b01d20b6400540e980d23734071c15f1b91031e0a98069870a009e01384f5004e038c034834d032a031a071c02722f60612034c027000a07142ad851c804f009c089834d22be4ea4015805105dd009e25e862106960b4c359915f004e0d34049806901c6054c96e851d01fe10641ce40e3897a45ec0c7851c80d3055c0aa92dd073d01664d889b3137201a44cc400580b20d341ad916506960b4c0028019071e02e47f890eb220a1472002c35b00b23e448b2834b05a60d34028835b000a058c1ab8b8f022243ac0714059869a0d6c8af93a9022644c40748051069612f401582d30c2e016482283bf0a610166028834d07ea058c1ad8f91000a0d5c8af93a902260e2c1c68ba100b2282a074d17103ea06541a6835b00a20014074816306ae05548bd8b8e81d30d6c8b240e381d20e3a06ec6bd063903469b980c5869a2b5a05dc0bb062e04c2054d24d0d15025634d81aa811b1d040d5808703961ae482e8061011a27448aa8a16810f2bb40108ad5035613ac043814702720d4c532822515e200a482e4087828e13ac09c835513cd005e00b816080f303dc0278c4480531ae424a401b871600ca009c001005200cc0a6814f09e603ec265838d1cfe136c0b48f2719e2006a000c001006606540e54001806614d400980a9071a00ac07d80d1012a021c05c80790232000427f81aa815314d4019802907160e34015814f01f604f4838817f0a16142457940138a6a00a401980e3092e46cc009802b029a053c06880a902d603ec1c582f7071a063409e907102fe142c84f812f23e202f2009c535005200cc0a680c5236635d417c8497006613fc28580fb07164d0c17b83e700260662062c0290066053c0a6849701c639fc7a38dd71a8600ac0548f6507160ee46798f36810b076c0e54029806605b40ca8029010a02fa014c033032a0e340158ceb005233b407d83a90001021e3718095093d0006793803307163cdc0fb8e7f005600040688f6501da033426d85030d9e0f7468e80dd1ed900a60b78e39024200cc1c68f271cfe33ac0c68195005602a47af83d102ea00a48e98168805300ac0008029010e031411c80fa82eb079c0fc80711ed905be7b28033032a0b7c615416d8e8200cc015838b18560e3409e873d016201bc0b6816f02ea38ec70f8e350dda14dc594417582ea3a047378e7b0dda11cc589416f805633b471c8f6d1e6e300c3768ce707922c4a0b6c033005604f403780d102de05b43a08ab682df00cc015874101a230ac55b874102de39e40ba8e3282df14e40e5416d8e8230ac67682df1ec905ae7cb860f0c2e08a4242412f825e02d20b4cd2702e6350a09fc03b000235da00bc13f002e355c0b68df6805705ec015416182c22b7a0b3c4751625052e1bf814a82c727dc5228369140900962f287c30cc200920b0c637193104a68bd8154824b474c28e411f8252047c0928e0122f637320a5cda105b2352209fc01702de060c6a6413b87e20cea09cc4ff044617a209bc1030781))) (q (q (ReplayFast.packedGroup 6 0x116023805113cd007600880ff105250ec94684f70a2e13bc57f40118c5203fc00880e3003a0d34013800522e20b2c1c180c700ea017c062805301fa191c1bf81f5119a237c46980451186068c0fe810300ba21cc047805b00c5023e36981950a6a172492e82fd2722161c39883190d0a208202ec8310c5e199c031843900b9016e0de83c100b9007602c80c700ea0b2400880e320ea03fc0ca805f00b6355443c8fbf22aa014c8bf81ab09e2041a008c2f500220d3400e808f010d0076008915500220d3403a82f501a6410443f88791f7e007405b8058803b208c06c801d137902de8a780c6816b021c061914f0109023e061907522aa0212008c0750022019a025c0ff053a1b4c3238629032a14d4418804b1329011607f829d0da6191c31481950a6a4104356888110fe208c025401181fe03c41da8027070645c400282f5032a040405a80b7018203b4041808f062e4104008887f03ea0dfc42988231e223a94799845d266e1a4415182a500890406080835700bd040632383830c5203fc0ca85352082220443f837f1046031c02f80fd0da6012c99b40f180b20ce401a8629281a014a075c21b1379029e5ff8b5b0aa635a204fc5cf032a14d4150866103e23aec2ab8ec080e7233400781950c7202042dd83ab08720174a23807324ee0ec2040c639001e0fec2ca809f288e06f409b815a803b4cfc35e801c80b713a405393a3010203ac08081b900b5029e274811b014e18f41108081020604040758477037203fc07840818c7a029c42d815b031a06441c680810ce22f0c65e411b89d20466053815902270cb40da88cd0246029c08180eb037202040c88156802b005465b40d1802a0342009c0150025041600a812a81ff005483840fd802a1a3207cc01510c103de00a815c80f7005403d40f5802a2a1205fc015017d03be00a80fc81db005408e40e9802a03d2073c0150ab9038e00a81c281bf005450a40db802a329a06cc015137d035e00a80de81ab005426540d3802a427a066c015236d032600a89ce818f005455440c5802a258a061c0151489030600a8a10817b00541bc40b7802a238205ac01511b902ce00a8ad88163005451140af802a2b1a054c015169d028e00a853281430054296409d802a14ba04dc0151409025600a8adc81230054537408f802a28da046c015155d022600a8a58810f005452a4085802a26e2041c015134901e600a89ec80ef005451c4075802a2cfa033c01514cd018e00a8b3280bf00544f44059802a2b5a02bc01515e5015600a8b1480a70054518404d83961b04026863106ae0d34029850b0b1a0fe2029c015009a1b040e5805300c241d4a138aae80a70054062404d839645541a680530a120b540264053802a27042c689d8809b00fc1a68015007e45544f481cb007e16348aa89c2807f00fc0268053002a00244f44053802a2bcc00a83790aba02bc02b852f1b6202d48d080750ad9013600a803f03962844162804d0aba284c1bc8353067e28dc1198f46809b005400489a4807f072c2c6803f009a284c00480571341013600a81cb0b1a00fc026875b11161d5c02980550e32015c29789d300d202bc02c936d23a602d435086a902a601d4082405980d236a42d6917b0005015e00a942680ab072c2c689c280a70054360800906f20144a1b8039802a029c00c80c3017a444c0fe803905fe0912028c4e9010500fe00a81cb0b1a1324297803f009b26f40048a86807f1b048c784eb0b1a1b641b6859b058a458423c85f322160bc42fe84d10be2117c3e0803f142600244cf403f802a1d6c44787a9028a050c1b6803f009a153c0c3815f01261eac1bc8299209a2742026c75b111e1ea41b6804d019a03043d5404d8eb6223c3d482c506da1b6402680510f5609bc0e682aa80a30b140af81710a9a0c2c29483db062a459a026cdd30f621edc3fe844700aa0f6c3a8854d039e0c3a01fc36d112241ec36c858f10d201dc62081cd03a210ec22083bb234e0aaa010c0151985007e00a8530803b0b1418b86d30f761f040ea82e1061629341844017865a06fc8bb89b505e617840818081056e028a00ac0b1003a005400b801f0e6e02b48bd806308a62dbc2f1401f8e82072c0108735003e1cf400a808724d213cc3094021803e005400b804c803f005400b91d3075e2e3a00ec73d0e82072c4358bd10dce005400b8b81003a44940498383016a311409a8c1912322fbc2a08ba91b4900765e88015002e120c39b8b8e802b007c39b80170e7a0e2c00f818d032a008400a805117a214ac00e8057023600fc1fe84f3217e122c0e580531a1a01647138f411ac2059a02cc19506be026a02bcda51e8605dc73a405180a2007c29384f7032a061c00b81cb0c520252028c73d003e149c0ca8021039602346b240158e7a007c00a852726760e348d080670c4a13dc0ca8187002e00840e5808d1aca025200ac191003e005c1c6818d032a0284295801d1a2229f408c8014803f0e1400f818d01de468c34c914b224a016200fc0fb002f1d0400b8385003d00ae282850915cd007e02b8051011201f400b802b071a468499d8375224a08ac354801b177201ca00bc057011201f4028805f003e005c8e98152803f022402b807d00a216b400f805701121cf403e80510109017e044805700fa1cf45e880510042017c00f8079010b) (ReplayFast.packedGroup 6 0x26b2002c00503964cc400080b90396010c5568d3d141900460a882f6801300a446f4007813200060088001001203bc00b801100a6001c00e803b002200240338357002a0a7410a8647000213ac815823f0b76068c9e0800680130024003801700460b9405e40238002001c3a381cb09d6005c008802701ce008a004c0070e8e072c00084c9002e004403e80a1007601840048069018e039c05e8115016500260038747000213240508017005a01f405e85ad05964db2000c0070e8e072c01281ab0066005c00880e7000218a416a86c101a64104440887910623efc01e925301be0ef4004403d802e0004008808311820322019c03b002200cc00a808720ea030a019c01100b2003c00b801101ce001c01982f905860cf4274807e80670d5400b80bd0022039c0038747039600cc7a280230a8601c4029403b8002004402f4025880606aa00bc007003a004400b8015069a0004069904110f23efc05a85350099005e1a680010022001c3a3832d119a072c012805900be076c1aa803b031a06441c2923324d6005c5d080c68077001c3a381cb004a076c2749233004100b60508092804b0d3400880d100470004008805f018e012402c4017800e0cb400780330075002604480af281a02c2000c009004a005c0088055000e0464279809d22aa0cb446681cb00220b9407380bd0002043c806811105da0192004c02500a218a400880090046072c1189155007e142406b80af075a02c2011c011001200940e580c3010e008c048816522aa026a011c025070d005e028804508a245542368033009600b43148007008a1c74440883110fe005c19680230872011c089814d0079012e0168629008a1c74440883110fe004414c80230872199c32380528047004490480cd0046016406385711a45011e003832d0c5200441798faf03464f0c2dd923d0cc6191c03b4045a2aa18a4008800900ce016406383ad00a500b635f8011002a008e0088007002e018a008c0110c86008c0228033005a001c29a84f3008e1b5c9ad888d0096016c2c68255135a003c196807d004206340c88385007626f40708ba102160b2438d8be310ca116c07c405b8096190c0118045000e14d4023935b11161d5c01684f30806270c7d38a4900fa00841c28a8708860452025c403059900b68aa80050059011e2018ac9008e0d9c0164047959209544ed4045a466004600881aa800b0dbc002402d8a6a13cc0289209004210e40c381fe80530dfc0134023803a001a008c0070c520044852801c802300a428b802306de13240518025039629d42758abf004e0e0c8268ae7152600444e8810b00fa0a7470d402980460dbc01281cb14ea13ac0038abf05ca0412012c747000d008e50b8023069a2afa011c00714ea00763a381ca802340f40824007800e455400e8007069a004432180ff004600b4022888f11161d5c8208047159e004407f8007069a008c014802d0c520114447801d11161d5ca1b8a8706da13a4418800f032a01cc188832b0652212c1e085bb21e604a41bf838902ae033c01240478c5e270a022c127284a13dc28b84ef151100b601180110c86095407540298022008c00e800701fe00a44458757208201ec00e80ff0022001c011802911161d5c820888d0f821b341a6864302620db401685bb0b8a2b4402289a9062e13849b28431034901162638034805b004400e80ff000e008c014834d11161d5c820888d104604c499b803480531b341a6928d284a505c1b384f70a2e13bc5604023803a001c1a680110c86279c12a802d0046410443c8f87005100b6008864313ce095487280068053049c547401d800e0d3400886430d7200a417a8d4f276e09544f34007800e1ae401482f5008e08944f3400781fe001c0168383032a00441b7801d11161d5ca1b84e90115001e00880ff000a0074447888b10621d5ca1b84e9000e009c8b8809706fe01144cf8fa713f901160028629059601cc2cb8a2a800f00440028a1300a2001a002c00506ce284a016c01106de00744458757286e0114028802c808b00441b7801d11161d5ca1b80450d9a2234411888f10621ea43d186430c5203fc0ca85351f4e090414e8847100e2654136866703de02ac2e680cb1d360dfc0258e97261e01ac60e917b1be100b6008836f003a222c3ab9041286e01144468823111e20c431480ff005a016c16a940d265e22a4452805d0b7622cc098405d86de017414f82a105aa1b340ca853500ea0eac425863b063e0b5c1ed81930ec23a3c3b6927f25ca22f496e8d2e80eb173405e809e80bb1b3432181950a6a093c33380dd0b7610e40658e9b06fe029a02dc02d00220dbc00e888b0eae50dc02280ff00b617244f085bb00ba00441b7801d11161d5c820807b13510176008836f003a222c3ab943709d2223c418862901fe0654007807321e6074c052815680b70dbc0ca884b062200f605e838e805b00441b7801d11161d5ca1b8045111a208c3e087bb111e20c407f8535137a016c02e89ad053e0a84366836f116613842948317058a173401e810903be043401682e280bb50dc2748629032a0b2c9ab859713c2020403985bb09b1016e008836f003a222c3ab9437008a223c4de80ff004e13a4446882310621ea4321826d06fe1b34314824f0b9e48ec4f086430cce065429a8073135a22ac18b80cb1d2d)) (q (ReplayFast.packedGroup 4 0x48948bc80f31f6200c4036400380160e14002802109e603540018001017200d40058385000a0084279849d06fe003c05080bd1eae3cf48aa80ba8007000400280b903960d348b880f70006036c685920726822892001c00100160e1405c8005004213cc05080f722e212747ab800320063382007c001000a02e400781ca8017001400f800a801f036c2c68d0c801700040028019004e002c007838f234600540748012802b0004099400f800a499c00d400d800a02fa005c001000a02e400c81cb00160e3c8d1806f01f600ac0278cec80170e2c0494005a46606ac0078005039613fc0068001001245c4034834d0032027400a860325ba002c0018eb703d236a2006c005001e45c41a6800d22f2072c27584ff002a014c3298056802b00fc042400d8002003c013917100d20d3400c8617045a0d1c04e936d0b5a45ec00680e50081003e00080050396003c0289155017a06ac02984ff0071003e002800f000202e404680950152045c03c400f839613fc02c80f5006d001600280010396142c05c81ab059a29d46a78a8708d218b43188acf042608948aa803f1491001600081cb017200641a68069004e45c4002837f11161d5c0ed810707660054007800911a60b2c017917902a2102c09691f301e5005600081cb0a1602e417a9183007e) (q (ReplayFast.packedGroup 1 0x8427980010016001405c83850012000c24e807d017a02848aa8ce1009e02b2004c00100160dfc00188cd070a0014010801922e20024165802f0022) (ReplayFast.packedGroup 0 0xe00340058385000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29379 : (runProg 6 (evenMask 217) (s29379,get4 s29379 0) p29379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h42 h62 h64 h77 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s29379 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),Z5201,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1914 117),(R Z6250 u77 77),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2732 53),Z7199,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3877,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1165,Z5411,Z1165,Z1165⟩,⟨Z2220,Z6430,Z2220,Z2220⟩,⟨Z2908,(R Z7368 u77 77),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z472 78),(R Z4314 u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1346,(R Z5731 u103 103),Z1346,Z1346⟩,⟨Z2406,Z6638,Z2406,Z2406⟩,⟨(R u128 Z3090 128),(R Z7592 u94 94),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u15 Z724 15),Z4676,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u96 Z1640 96),Z6034,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2560,Z6937,Z2560,Z2560⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),(R Z5265 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1973 102),(R Z6284 u77 77),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 Z2751 117),Z7243,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u102 Z264 102),Z4127,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1192,(R (R (R Z5467 u42 42) u91 91) u106 106),Z1192,Z1192⟩,⟨Z2242,(R Z6493 u94 94),Z2242,Z2242⟩,⟨(R u121 Z2934 121),Z7431,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4398,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1415 u32 32),(R (R Z5767 u42 42) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2428,Z6702,Z2428,Z2428⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7649 u94 94),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z5065,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6082,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2634,Z6989,Z2634,Z2634⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3793,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1099,(R Z5313 u91 91),Z1099,Z1099⟩,⟨Z2039,Z6324,Z2039,Z2039⟩,⟨(R u53 Z2807 53),Z7278,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4186,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1231,(R Z5534 u103 103),Z1231,Z1231⟩,⟨(R Z2291 u106 106),(R Z6537 u94 94),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7458,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4554 u42 42) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1471 u61 61),Z5789,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2463,(R Z6845 u94 94),Z2463,Z2463⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7734 u94 94),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z911,(R Z5104 u103 103),Z911,Z911⟩,⟨(R Z1813 u103 103),Z6136,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2669,Z7040,Z2669,Z2669⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3833,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1134,(R (R Z5376 u42 42) u106 106),Z1134,Z1134⟩,⟨(R u57 Z2102 57),Z6370,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2878,(R Z7323 u77 77),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z379 68),Z4251,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1311,Z5576,Z1311,Z1311⟩,⟨(R Z2344 u77 77),Z6570,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u121 Z3027 121),(R Z7512 u94 94),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4586 u42 42) u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1566,Z5970,Z1566,Z1566⟩,⟨Z2493,Z6913,Z2493,Z2493⟩,⟨Z3353,Z7782,Z3353,Z3353⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5151 u42 42) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1848 68),(R Z6196 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2706,(R Z7177 u77 77),Z2706,Z2706⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),(R (R Z5211 u91 91) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1954 102),(R (R Z6256 u77 77) u94 94),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2738 117),Z7218,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3881,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1174,(R Z5423 u91 91),Z1174,Z1174⟩,⟨Z2225,Z6450,Z2225,Z2225⟩,⟨(R u57 Z2918 57),(R Z7395 u77 77),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z499 15),(R (R (R Z4332 u42 42) u91 91) u106 106),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1363,(R Z5749 u103 103),Z1363,Z1363⟩,⟨(R u15 Z2410 15),Z6654,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3094,Z7602,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z767 15),Z4692,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6046,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2585,Z6942,Z2585,Z2585⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3762,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5270 u42 42) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1981,Z6297,Z1981,Z1981⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7250 u94 94),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z281,Z4135,Z281,Z281⟩,⟨(R Z1207 u32 32),(R (R (R Z5472 u42 42) u91 91) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2259,Z6502,Z2259,Z2259⟩,⟨(R u121 Z2938 121),Z7439,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4412,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1431 96),(R (R Z5771 u42 42) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2448 u103 103),Z6781,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7670,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z877,Z5074,Z877,Z877⟩,⟨(R u102 Z1744 102),Z6092,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2647,(R Z6998 u94 94),Z2647,Z2647⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3799,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,(R (R Z5330 u42 42) u106 106),Z1108,Z1108⟩,⟨(R Z2056 u38 38),Z6334,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u53 Z2817 53),Z7290,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4210 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),(R (R Z5542 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,(R Z6545 u94 94),Z2295,Z2295⟩,⟨(R u121 Z2981 121),Z7474,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4562 u42 42) u106 106),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R Z1495 u94 94),Z5811,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2472,Z6898,Z2472,Z2472⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7739 u94 94),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z916,Z5108,Z916,Z916⟩,⟨(R Z1817 u103 103),Z6150,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2677,(R Z7065 u77 77),Z2677,Z2677⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3854,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,Z5382,Z1151,Z1151⟩,⟨(R u121 Z2126 121),Z6386,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2885 u64 64),(R Z7337 u77 77),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4274 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,(R (R (R Z5709 u42 42) u103 103) u106 106),Z1317,Z1317⟩,⟨Z2348,Z6590,Z2348,Z2348⟩,⟨(R u121 Z3039 121),Z7536,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4604,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u15 Z1570 15),Z5986,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2498,(R Z6919 u77 77),Z2498,Z2498⟩,⟨Z3372,Z7788,Z3372,Z3372⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5156 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),Z6206,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2715,(R Z7183 u77 77),Z2715,Z2715⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3730,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,(R Z5221 u91 91),Z1018,Z1018⟩,⟨(R u102 Z1963 102),(R Z6268 u77 77),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2742 117),Z7227,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3885,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1178,(R Z5430 u91 91),Z1178,Z1178⟩,⟨Z2234,Z6458,Z2234,Z2234⟩,⟨(R u57 Z2926 57),Z7411,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4354 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1394,(R (R Z5757 u42 42) u106 106),Z1394,Z1394⟩,⟨(R u15 Z2414 15),Z6664,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3098,(R Z7633 u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4706,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1659,Z6058,Z1659,Z1659⟩,⟨Z2602,Z6962,Z2602,Z2602⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3778,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1076,(R (R Z5276 u42 42) u106 106),Z1076,Z1076⟩,⟨Z1998,Z6306,Z1998,Z1998⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7258,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4152 u42 42) u106 106),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1213 96),(R Z5493 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2268 u42 42),Z6514,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2943 121),(R Z7447 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4524 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1436,(R (R Z5776 u42 42) u106 106),Z1436,Z1436⟩,⟨(R (R Z2452 u79 79) u103 103),Z6797,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R Z3237 u61 61),(R Z7688 u94 94),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z888,Z5080,Z888,Z888⟩,⟨Z1771,(R Z6108 u77 77),Z1771,Z1771⟩,⟨Z2660,Z7006,Z2660,Z2660⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3805,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1123 u94 94),Z5334,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u102 Z2071 102),Z6342,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u53 Z2821 53),(R Z7298 u77 77),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4220,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R (R Z5546 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2313,(R Z6550 u94 94),Z2313,Z2313⟩,⟨(R u57 Z3002 57),Z7480,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4570 u42 42) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1505,Z5854,Z1505,Z1505⟩,⟨(R u128 Z2483 128),Z6905,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3321,(R Z7754 u94 94),Z3321,Z3321⟩⟩,⟨⟨Z935,(R (R (R Z5138 u42 42) u103 103) u106 106),Z935,Z935⟩,⟨(R u4 Z1827 4),(R Z6170 u77 77),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2689,Z7098,Z2689,Z2689⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3861,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1156,Z5398,Z1156,Z1156⟩,⟨Z2194,Z6402,Z2194,Z2194⟩,⟨Z2897,(R Z7350 u77 77),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z427 65),Z4290,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1334,(R (R (R Z5714 u42 42) u103 103) u106 106),Z1334,Z1334⟩,⟨(R u78 Z2378 78),Z6606,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3074 u64 64),(R Z7568 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4632,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1581 96),Z5998,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6926 u77 77),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3378,Z7824,Z3378,Z3378⟩⟩,⟨⟨(R u4 Z982 4),Z5183,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1863 68),Z6220,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),Z7190,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R Z5260 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 Z1968 102),(R Z6276 u77 77),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u117 Z2747 117),Z7233,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3938,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1182,(R (R Z5463 u91 91) u103 103),Z1182,Z1182⟩,⟨Z2238,Z6474,Z2238,Z2238⟩,⟨(R u121 Z2930 121),(R Z7424 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z546,(R Z4366 u91 91),Z546,Z546⟩,⟨Z1403,(R (R Z5762 u42 42) u106 106),Z1403,Z1403⟩,⟨Z2418,Z6680,Z2418,Z2418⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7645 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z5057,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z6070,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,Z6973,Z2610,Z2610⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3786,Z88,Z88⟩,⟨Z1090,Z5302,Z1090,Z1090⟩,⟨Z2030,Z6314,Z2030,Z2030⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7262,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z334,Z4172,Z334,Z334⟩,⟨(R u96 Z1222 96),(R Z5502 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2285,Z6526,Z2285,Z2285⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z7451 u94 94),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4540 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,(R (R Z5782 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2456,Z6820,Z2456,Z2456⟩,⟨Z3263,Z7718,Z3263,Z3263⟩⟩,⟨⟨Z901,Z5087,Z901,Z901⟩,⟨Z1788,Z6122,Z1788,Z1788⟩,⟨Z2665,Z7024,Z2665,Z2665⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3827,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1127 u94 94),(R Z5372 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2081 u103 103),Z6358,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2843 117),(R Z7304 u77 77),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4242,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1300,Z5558,Z1300,Z1300⟩,⟨(R Z2320 u61 61),(R Z6558 u94 94),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u57 Z3012 57),(R Z7502 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u78 (R Z703 u77 77) 78) u94 94),(R (R Z4575 u42 42) u106 106),(R (R u78 (R Z703 u77 77) 78) u94 94),(R (R u78 (R Z703 u77 77) 78) u94 94)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5954,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2489,Z6909,Z2489,Z2489⟩,⟨Z3337,(R Z7763 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z942,(R Z5147 u103 103),Z942,Z942⟩,⟨(R u4 Z1834 4),Z6186,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2697,Z7149,Z2697,Z2697⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3873,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1161,Z5405,Z1161,Z1161⟩,⟨Z2215,Z6414,Z2215,Z2215⟩,⟨(R u128 Z2902 128),(R Z7364 u77 77),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R Z461 u14 14),Z4296,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1338,(R Z5724 u103 103),Z1338,Z1338⟩,⟨Z2402,Z6620,Z2402,Z2402⟩,⟨Z3086,(R Z7578 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z720 15),Z4655,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1605 u79 79) u91 91),Z6018,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6930 u77 77),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3415,Z7834,Z3415,Z3415⟩⟩,⟨⟨(R u4 Z989 4),Z5194,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1893 u38 38),(R Z6234 u77 77),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u53 Z2726 53),Z7194,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3686,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),Z5203,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1917 117),(R Z6252 u77 77),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2735 53),Z7200,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z175,Z3878,Z175,Z175⟩,⟨Z1167,Z5412,Z1167,Z1167⟩,⟨Z2222,Z6434,Z2222,Z2222⟩,⟨(R u57 Z2914 57),(R Z7383 u77 77),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4326 u91 91) u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1347,(R Z5734 u103 103),Z1347,Z1347⟩,⟨Z2407,Z6642,Z2407,Z2407⟩,⟨(R u128 Z3091 128),(R Z7594 u94 94),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u15 Z725 15),Z4678,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z6038 u77 77),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2576,Z6938,Z2576,Z2576⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),(R Z5267 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1974 102),(R Z6286 u77 77),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u117 Z2752 117),Z7244,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4130 u91 91),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1195,(R (R (R Z5468 u42 42) u91 91) u106 106),Z1195,Z1195⟩,⟨Z2248,(R Z6494 u94 94),Z2248,Z2248⟩,⟨(R u121 Z2935 121),Z7432,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4404,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1417 u32 32),(R (R Z5768 u42 42) u106 106),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2430,Z6704,Z2430,Z2430⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7650 u94 94),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z864,Z5070,Z864,Z864⟩,⟨(R Z1736 u42 42),Z6086,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2635,(R Z6992 u94 94),Z2635,Z2635⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3794,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,(R (R (R Z5317 u42 42) u91 91) u106 106),Z1100,Z1100⟩,⟨Z2040,Z6326,Z2040,Z2040⟩,⟨(R u53 Z2808 53),Z7280,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4194 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,(R Z5536 u103 103),Z1235,Z1235⟩,⟨(R Z2292 u106 106),(R Z6538 u94 94),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2955 57),Z7459,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4556 u42 42) u106 106),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1472 u61 61),Z5795,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2465,Z6853,Z2465,Z2465⟩,⟨(R u128 Z3307 128),(R Z7735 u94 94),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z913,(R (R Z5105 u42 42) u106 106),Z913,Z913⟩,⟨(R Z1814 u103 103),Z6138,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2670,Z7042,Z2670,Z2670⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3835,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,(R (R Z5378 u42 42) u106 106),Z1135,Z1135⟩,⟨(R u121 Z2121 121),Z6374,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2880 u64 64),(R Z7329 u77 77),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z387,Z4252,Z387,Z387⟩,⟨Z1312,Z5583,Z1312,Z1312⟩,⟨(R Z2345 u77 77),Z6578,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u121 Z3028 121),Z7520,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4587 u42 42) u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u15 Z1567 15),Z5974,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u128 Z2494 128),Z6914,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3355,Z7783,Z3355,Z3355⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z5152 u42 42) u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1851 68),Z6197,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2707,(R (R Z7178 u77 77) u94 94),Z2707,Z2707⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3726,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),(R (R (R Z5212 u42 42) u91 91) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1959 102),(R Z6258 u77 77),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u117 Z2739 117),Z7223,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3882,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1175,(R Z5424 u91 91),Z1175,Z1175⟩,⟨Z2228,(R Z6453 u94 94),Z2228,Z2228⟩,⟨(R u57 Z2920 57),Z7399,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4344 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1364,(R (R Z5753 u42 42) u106 106),Z1364,Z1364⟩,⟨(R u15 Z2411 15),Z6656,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u128 Z3095 128),Z7603,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4694,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6049,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2599,Z6943,Z2599,Z2599⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3763,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5271 u42 42) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1982,Z6298,Z1982,Z1982⟩,⟨(R u53 Z2757 53),(R Z7251 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4149 u42 42) u106 106),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1208 u32 32),(R Z5476 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2264 u42 42),Z6506,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2940 121),Z7441,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4514 u42 42) u103 103) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1432 96),(R (R Z5773 u42 42) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6787,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7673,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z882,(R Z5077 u103 103),Z882,Z882⟩,⟨(R u102 Z1750 102),Z6094,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2648,Z7003,Z2648,Z2648⟩,Z3542⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3800,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1114,Z5331,Z1114,Z1114⟩,⟨(R u102 Z2067 102),Z6336,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u53 Z2818 53),(R Z7295 u77 77),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4212 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),(R (R Z5543 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2296,(R Z6546 u94 94),Z2296,Z2296⟩,⟨(R (R Z2998 u106 106) u126 126),Z7475,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4563 u42 42) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1496 u77 77) u94 94),Z5819,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R Z2475 u64 64),(R Z6901 u77 77),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R u128 (R Z3311 u126 126) 128),(R Z7745 u94 94),(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨Z917,Z5111,Z917,Z917⟩,⟨Z1818,Z6154,Z1818,Z1818⟩,⟨Z2681,Z7070,Z2681,Z2681⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3858,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1153,Z5383,Z1153,Z1153⟩,⟨(R u121 Z2128 121),Z6390,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2891,(R Z7338 u77 77),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4275 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,(R (R (R Z5710 u42 42) u103 103) u106 106),Z1328,Z1328⟩,⟨(R u62 Z2351 62),Z6592,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3052,Z7549,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z713 15),Z4608,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1571,(R Z5989 u94 94),Z1571,Z1571⟩,⟨(R u128 Z2499 128),(R Z6920 u77 77),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3373,Z7791,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z976 4),Z5165,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),Z6210,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2716,(R Z7184 u77 77),Z2716,Z2716⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5225 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u102 Z1965 102),(R Z6270 u77 77),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u117 Z2743 117),(R Z7228 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z225 u77 77),Z3902,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1179,(R (R (R (R Z5454 u42 42) u91 91) u103 103) u106 106),Z1179,Z1179⟩,⟨Z2235,Z6462,Z2235,Z2235⟩,⟨(R u57 Z2927 57),Z7420,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4356 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1396,(R (R Z5758 u42 42) u106 106),Z1396,Z1396⟩,⟨Z2415,Z6666,Z2415,Z2415⟩,⟨Z3102,Z7641,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z799 78),Z4708,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u1 Z1663 1),(R Z6061 u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z6967,Z2607,Z2607⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3780,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1078,Z5287,Z1078,Z1078⟩,⟨Z2001,(R Z6309 u94 94),Z2001,Z2001⟩,⟨(R u117 Z2780 117),Z7259,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4166,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1216 96),(R Z5494 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2274,Z6518,Z2274,Z2274⟩,⟨(R u121 Z2944 121),(R Z7448 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4530 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1438 96),(R (R Z5778 u42 42) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6803,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u128 Z3244 128),(R Z7693 u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z892,Z5081,Z892,Z892⟩,⟨Z1773,Z6110,Z1773,Z1773⟩,⟨Z2661,Z7007,Z2661,Z2661⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3806,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1124 u94 94),Z5336,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u102 Z2072 102),Z6344,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u53 Z2822 53),(R Z7301 u77 77),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4230,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R (R Z5547 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2316 u61 61),(R Z6553 u94 94),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u57 Z3003 57),Z7483,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u78 (R Z699 u77 77) 78) u94 94),(R (R Z4572 u42 42) u106 106),(R (R u78 (R Z699 u77 77) 78) u94 94),(R (R u78 (R Z699 u77 77) 78) u94 94)⟩,⟨(R u62 Z1507 62),Z5856,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u128 Z2486 128),Z6906,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3323,(R Z7756 u94 94),Z3323,Z3323⟩⟩,⟨⟨Z938,(R Z5140 u103 103),Z938,Z938⟩,⟨(R u4 Z1828 4),Z6174,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2690,(R Z7108 u94 94),Z2690,Z2690⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3862,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1157,Z5402,Z1157,Z1157⟩,⟨Z2196,Z6406,Z2196,Z2196⟩,⟨(R u128 Z2899 128),(R (R Z7353 u77 77) u94 94),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4291,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1335 u94 94),(R (R (R Z5716 u42 42) u103 103) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6610,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R Z3075 u64 64),Z7574,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4636,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1583 96),Z6002,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6927 u77 77),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3380,Z7827,Z3380,Z3380⟩⟩,⟨⟨(R u4 Z984 4),Z5184,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1864 68),Z6222,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),Z7191,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1041 53),(R Z5262 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u102 Z1970 102),(R Z6278 u77 77),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u117 Z2748 117),Z7235,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3942,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1183,(R (R (R Z5464 u42 42) u91 91) u106 106),Z1183,Z1183⟩,⟨Z2239,Z6478,Z2239,Z2239⟩,⟨(R u121 Z2931 121),Z7425,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4368 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1404,(R (R Z5763 u42 42) u106 106),Z1404,Z1404⟩,⟨(R u15 Z2419 15),Z6682,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u62 Z3177 62),(R Z7646 u94 94),(R u62 Z3177 62),(R u62 Z3177 62)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5058 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z6074,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6978,Z2611,Z2611⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3787,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1091,Z5306,Z1091,Z1091⟩,⟨Z2035,Z6318,Z2035,Z2035⟩,⟨(R u117 Z2786 117),Z7263,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4175,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1223 96),(R Z5505 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2287,(R Z6533 u94 94),Z2287,Z2287⟩,⟨(R u57 Z2948 57),Z7455,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4542 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1450,(R (R Z5783 u42 42) u106 106),Z1450,Z1450⟩,⟨Z2458,Z6823,Z2458,Z2458⟩,⟨(R u128 Z3295 128),Z7720,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z903,(R Z5088 u91 91),Z903,Z903⟩,⟨Z1789,Z6126,Z1789,Z1789⟩,⟨Z2666,Z7028,Z2666,Z2666⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3828,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1128 u94 94),(R (R Z5373 u42 42) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,(R Z6361 u94 94),Z2083,Z2083⟩,⟨(R u117 Z2845 117),(R Z7305 u77 77),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4244,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,Z5559,Z1302,Z1302⟩,⟨(R Z2321 u61 61),(R Z6560 u94 94),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u57 Z3013 57),Z7503,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4576 u42 42) u106 106),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1553,Z5958,Z1553,Z1553⟩,⟨(R u128 Z2490 128),Z6910,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3341,(R Z7766 u94 94),Z3341,Z3341⟩⟩,⟨⟨Z944,(R (R Z5148 u42 42) u106 106),Z944,Z944⟩,⟨(R u4 Z1836 4),Z6190,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2700,Z7164,Z2700,Z2700⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3874,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1162,Z5407,Z1162,Z1162⟩,⟨Z2216,Z6418,Z2216,Z2216⟩,⟨(R u128 Z2903 128),(R Z7365 u77 77),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4309,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1339 u94 94),(R Z5725 u103 103),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2403,Z6622,Z2403,Z2403⟩,⟨Z3087,Z7584,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z721 15),Z4659,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1637 96),Z6020,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6934,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3417,Z7837,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z990 4),(R Z5197 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6238 u77 77),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2728 53),Z7196,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1008 68),Z5207,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 Z1951 102),(R (R Z6253 u77 77) u94 94),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7212,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u1 Z176 1),Z3879,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1169,(R (R Z5420 u91 91) u103 103),Z1169,Z1169⟩,⟨Z2223,Z6440,Z2223,Z2223⟩,⟨(R u57 Z2916 57),(R Z7385 u77 77),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4328 u91 91) u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1349,(R Z5737 u103 103),Z1349,Z1349⟩,⟨(R u15 Z2408 15),Z6644,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3092,(R Z7595 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z729 15),Z4682,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6041,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2581,Z6940,Z2581,Z2581⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1059 117),(R (R Z5268 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1975 102),Z6294,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2753,Z7245,Z2753,Z2753⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z4133,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1198,(R (R (R Z5469 u42 42) u91 91) u106 106),Z1198,Z1198⟩,⟨Z2249,Z6498,Z2249,Z2249⟩,⟨(R u121 Z2936 121),(R Z7434 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4406,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1419 u32 32),(R (R Z5769 u42 42) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2433,Z6728,Z2433,Z2433⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7656,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z869,Z5072,Z869,Z869⟩,⟨(R (R Z1737 u38 38) u42 42),Z6089,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2639,(R Z6995 u94 94),Z2639,Z2639⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3795,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,(R Z5326 u91 91),Z1101,Z1101⟩,⟨(R Z2052 u38 38),Z6328,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2809 53),Z7284,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4196 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),(R Z5539 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2293,(R Z6541 u94 94),Z2293,Z2293⟩,⟨(R u121 Z2974 121),Z7465,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4558 u42 42) u106 106),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1473 u61 61),Z5801,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2467,Z6866,Z2467,Z2467⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z7736 u94 94),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨Z914,Z5106,Z914,Z914⟩,⟨Z1815,Z6142,Z1815,Z1815⟩,⟨Z2671,Z7044,Z2671,Z2671⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3837,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1137,(R (R Z5379 u42 42) u106 106),Z1137,Z1137⟩,⟨(R u121 Z2123 121),Z6378,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2881 u64 64),(R (R Z7333 u77 77) u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4254 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1313,Z5585,Z1313,Z1313⟩,⟨(R Z2346 u77 77),Z6580,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u121 Z3036 121),(R Z7522 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4588 u42 42) u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1568,Z5978,Z1568,Z1568⟩,⟨(R u128 Z2496 128),Z6915,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3357,Z7784,Z3357,Z3357⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5153 u42 42) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1853 68),Z6198,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2713,(R Z7179 u77 77),Z2713,Z2713⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R Z5214 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1961 102),(R Z6262 u77 77),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u117 Z2740 117),Z7224,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3883,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1176,(R Z5425 u91 91),Z1176,Z1176⟩,⟨Z2230,(R Z6454 u94 94),Z2230,Z2230⟩,⟨(R u57 Z2921 57),Z7408,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z517,(R Z4346 u91 91),Z517,Z517⟩,⟨Z1365,(R (R Z5754 u42 42) u106 106),Z1365,Z1365⟩,⟨Z2412,Z6658,Z2412,Z2412⟩,⟨(R u128 Z3096 128),Z7615,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4696,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6050,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2600,Z6944,Z2600,Z2600⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3775,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5273 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,Z6301,Z1984,Z1984⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7252 u94 94),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u15 Z295 15),(R (R Z4150 u42 42) u106 106),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u96 Z1210 96),(R Z5485 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2266 u42 42),Z6510,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2941 121),Z7442,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4516 u42 42) u103 103) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1433 96),(R (R Z5774 u42 42) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2450 u79 79),Z6790,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7675,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z885,(R (R Z5078 u42 42) u106 106),Z885,Z885⟩,⟨(R Z1762 u106 106),Z6102,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2649,Z7004,Z2649,Z2649⟩,Z3545⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3801,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1115,Z5332,Z1115,Z1115⟩,⟨(R u102 Z2068 102),Z6338,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u53 Z2819 53),(R Z7296 u77 77),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4214 u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),(R (R Z5544 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2299,(R Z6548 u94 94),Z2299,Z2299⟩,⟨(R u57 Z3000 57),Z7476,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4564 u42 42) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1497 u77 77) u94 94),Z5822,(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R Z2477 u64 64),Z6902,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3317,(R Z7749 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z922,Z5112,Z922,Z922⟩,⟨(R u4 Z1822 4),Z6160,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2683,Z7079,Z2683,Z2683⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3859,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1154,Z5390,Z1154,Z1154⟩,⟨Z2189,Z6392,Z2189,Z2189⟩,⟨(R u128 Z2893 128),(R Z7340 u77 77),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4276 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1329,(R (R (R Z5711 u42 42) u103 103) u106 106),Z1329,Z1329⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),Z6594,(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨Z3072,Z7558,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z714 15),Z4612,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1572 15),(R Z5990 u94 94),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u128 Z2500 128),(R Z6921 u77 77),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3375,Z7794,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z978 4),Z5171,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),Z6212,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2717,(R Z7185 u77 77),Z2717,Z2717⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),Z5234,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z1966 102),(R Z6272 u77 77),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 Z2744 117),Z7229,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z228,(R Z3930 u103 103),Z228,Z228⟩,⟨Z1180,(R (R Z5456 u91 91) u103 103),Z1180,Z1180⟩,⟨Z2236,Z6466,Z2236,Z2236⟩,⟨(R u57 Z2928 57),Z7421,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4358 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1397,(R (R Z5760 u42 42) u106 106),Z1397,Z1397⟩,⟨(R u15 Z2416 15),Z6674,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7643 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4719,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u1 Z1666 1),(R Z6062 u94 94),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2608,Z6968,Z2608,Z2608⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3783,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1087,Z5289,Z1087,Z1087⟩,⟨Z2002,(R Z6310 u94 94),Z2002,Z2002⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7260,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4167,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1217 96),(R Z5498 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2276,Z6522,Z2276,Z2276⟩,⟨(R u121 Z2945 121),(R Z7449 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4536 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1439 96),(R (R Z5779 u42 42) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2454,Z6815,Z2454,Z2454⟩,⟨(R u128 Z3245 128),Z7701,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z895,Z5082,Z895,Z895⟩,⟨Z1782,Z6114,Z1782,Z1782⟩,⟨Z2662,Z7019,Z2662,Z2662⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3823,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1125,Z5339,Z1125,Z1125⟩,⟨Z2073,Z6350,Z2073,Z2073⟩,⟨(R u117 Z2833 117),(R Z7302 u77 77),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4234,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1288,(R (R Z5548 u42 42) u106 106),Z1288,Z1288⟩,⟨(R Z2318 u61 61),(R Z6554 u94 94),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u57 Z3010 57),Z7486,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 (R Z701 u77 77) 78) u94 94),(R (R Z4573 u42 42) u106 106),(R (R u78 (R Z701 u77 77) 78) u94 94),(R (R u78 (R Z701 u77 77) 78) u94 94)⟩,⟨(R u62 Z1509 62),Z5867,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2487,(R Z6907 u94 94),Z2487,Z2487⟩,⟨Z3325,(R Z7759 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z940,(R Z5142 u103 103),Z940,Z940⟩,⟨(R u4 Z1831 4),Z6178,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2693,Z7119,Z2693,Z2693⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3866,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1158,Z5403,Z1158,Z1158⟩,⟨Z2198,(R Z6409 u94 94),Z2198,Z2198⟩,⟨(R u128 Z2900 128),(R (R Z7356 u77 77) u94 94),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z436 u77 77),Z4292,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R Z1336 u94 94),(R Z5717 u103 103),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u102 (R u78 Z2389 78) 102),Z6614,(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R u128 Z3084 128),Z7575,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u15 Z718 15),Z4640,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 Z1588 96),Z6006,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6928 u77 77),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3412,Z7830,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z986 4),Z5186,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,Z6224,Z1871,Z1871⟩,⟨(R u53 Z2724 53),(R Z7192 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1043 53),(R Z5263 u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u102 Z1971 102),(R Z6280 u77 77),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u117 Z2749 117),(R Z7238 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3958,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1186,(R (R (R Z5465 u42 42) u91 91) u106 106),Z1186,Z1186⟩,⟨Z2240,Z6484,Z2240,Z2240⟩,⟨(R u121 Z2932 121),Z7428,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4382 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1409,(R (R Z5764 u42 42) u106 106),Z1409,Z1409⟩,⟨(R u15 Z2420 15),Z6692,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7647 u94 94),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z5059,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z6078,Z1706,Z1706⟩,⟨Z2613,Z6979,Z2613,Z2613⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3789,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,Z5309,Z1093,Z1093⟩,⟨Z2036,Z6320,Z2036,Z2036⟩,⟨(R u117 (R u102 Z2789 102) 117),Z7269,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4178,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1226 96),(R Z5507 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2289 u106 106),(R Z6534 u94 94),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2950 57),Z7456,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4543 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1469 u61 61),(R (R Z5785 u42 42) u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2459,Z6826,Z2459,Z2459⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7724,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨Z905,(R (R (R Z5092 u42 42) u91 91) u106 106),Z905,Z905⟩,⟨Z1790,(R Z6129 u94 94),Z1790,Z1790⟩,⟨Z2667,Z7031,Z2667,Z2667⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3829,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1129,(R (R Z5374 u42 42) u106 106),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z6362 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2847 117),(R Z7317 u77 77),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4249,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1305,Z5565,Z1305,Z1305⟩,⟨Z2322,(R Z6561 u94 94),Z2322,Z2322⟩,⟨(R u57 Z3014 57),Z7509,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4578 u42 42) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1564,Z5962,Z1564,Z1564⟩,⟨Z2491,Z6911,Z2491,Z2491⟩,⟨Z3351,Z7773,Z3351,Z3351⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z5149 u42 42) u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1837 4),(R Z6193 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2701,(R Z7173 u77 77),Z2701,Z2701⟩,Z3601⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3875,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1163,Z5408,Z1163,Z1163⟩,⟨Z2217,Z6422,Z2217,Z2217⟩,⟨Z2904,(R Z7366 u77 77),Z2904,Z2904⟩⟩,⟨⟨(R Z464 u42 42),Z4310,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1340 u94 94),(R Z5728 u103 103),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2404,Z6630,Z2404,Z2404⟩,⟨Z3088,Z7586,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z722 15),Z4674,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1638 96),Z6022,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6935,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3418,Z7840,Z3418,Z3418⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5198 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6242 u77 77),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2729 53),Z7197,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3696,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),(R Z5208 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z1952 102),(R (R Z6254 u77 77) u94 94),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u117 Z2737 117),(R Z7217 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3880,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1172,(R (R (R Z5421 u42 42) u91 91) u106 106),Z1172,Z1172⟩,⟨Z2224,Z6442,Z2224,Z2224⟩,⟨(R u57 Z2917 57),(R Z7389 u77 77),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z493,(R (R (R Z4330 u42 42) u91 91) u106 106),Z493,Z493⟩,⟨Z1358,(R Z5744 u103 103),Z1358,Z1358⟩,⟨Z2409,Z6646,Z2409,Z2409⟩,⟨Z3093,Z7601,Z3093,Z3093⟩⟩,⟨⟨Z758,Z4690,Z758,Z758⟩,⟨(R u96 Z1649 96),Z6042,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2582,Z6941,Z2582,Z2582⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R (R Z5269 u42 42) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1976 102),Z6296,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u53 Z2754 53),(R Z7248 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z4134,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R Z1203 u32 32),(R (R (R Z5470 u42 42) u91 91) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2250,Z6500,Z2250,Z2250⟩,⟨(R u121 Z2937 121),Z7438,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4408,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1420 u32 32),(R (R Z5770 u42 42) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2439,Z6761,Z2439,Z2439⟩,⟨Z3211,Z7657,Z3211,Z3211⟩⟩,⟨⟨Z875,(R Z5073 u91 91),Z875,Z875⟩,⟨(R (R Z1738 u38 38) u42 42),Z6090,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2645,(R Z6996 u94 94),Z2645,Z2645⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3797,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1103,(R Z5329 u103 103),Z1103,Z1103⟩,⟨(R Z2053 u38 38),Z6330,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u53 Z2810 53),Z7287,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4198,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R Z5541 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2294 u106 106),(R Z6542 u94 94),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2976 121),Z7471,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4560 u42 42) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1484,Z5802,Z1484,Z1484⟩,⟨Z2469,Z6875,Z2469,Z2469⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z7738 u94 94),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨Z915,Z5107,Z915,Z915⟩,⟨(R Z1816 u103 103),Z6146,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2674,Z7050,Z2674,Z2674⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3840,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1146,(R (R Z5381 u42 42) u106 106),Z1146,Z1146⟩,⟨(R u121 Z2125 121),Z6382,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2883 u64 64),(R Z7334 u77 77),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4256 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1316,(R (R (R Z5708 u42 42) u103 103) u106 106),Z1316,Z1316⟩,⟨(R Z2347 u77 77),Z6582,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u121 Z3037 121),(R Z7528 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4596,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1569 15),Z5982,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u128 Z2497 128),(R Z6917 u77 77),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3359,Z7787,Z3359,Z3359⟩⟩,⟨⟨Z970,(R (R Z5154 u42 42) u106 106),Z970,Z970⟩,⟨(R u68 Z1854 68),Z6202,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2714,(R Z7182 u77 77),Z2714,Z2714⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1016 68),(R Z5219 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1962 102),(R Z6266 u77 77),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2741 117),Z7225,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3884,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1177,(R Z5428 u91 91),Z1177,Z1177⟩,⟨Z2233,(R Z6456 u94 94),Z2233,Z2233⟩,⟨(R u57 Z2922 57),Z7409,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z523,(R Z4352 u91 91),Z523,Z523⟩,⟨Z1367,(R (R Z5755 u42 42) u106 106),Z1367,Z1367⟩,⟨Z2413,Z6662,Z2413,Z2413⟩,⟨(R u128 Z3097 128),Z7620,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u78 Z797 78),Z4700,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6054,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2601,(R Z6961 u94 94),Z2601,Z2601⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3776,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5274 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,Z6302,Z1995,Z1995⟩,⟨(R u53 Z2760 53),(R Z7254 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4151 u42 42) u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1212,(R Z5487 u91 91),Z1212,Z1212⟩,⟨Z2267,Z6512,Z2267,Z2267⟩,⟨(R u121 Z2942 121),(R Z7444 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4520 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1435,(R (R Z5775 u42 42) u106 106),Z1435,Z1435⟩,⟨(R (R Z2451 u79 79) u103 103),Z6791,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7679,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z887,Z5079,Z887,Z887⟩,⟨Z1765,(R Z6106 u77 77),Z1765,Z1765⟩,⟨Z2658,Z7005,Z2658,Z2658⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3803,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1118,Z5333,Z1118,Z1118⟩,⟨(R u102 Z2070 102),Z6340,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u53 Z2820 53),(R (R Z7297 u77 77) u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4216 u42 42) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R (R Z5545 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2304,(R Z6549 u94 94),Z2304,Z2304⟩,⟨(R u57 Z3001 57),Z7479,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4566 u42 42) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1498 u77 77) u94 94),Z5836,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R Z2478 u64 64),Z6904,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3319,(R Z7751 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z928,Z5114,Z928,Z928⟩,⟨(R u4 Z1825 4),Z6162,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2684,Z7096,Z2684,Z2684⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3860,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1155,Z5396,Z1155,Z1155⟩,⟨Z2191,Z6394,Z2191,Z2191⟩,⟨Z2895,(R Z7344 u77 77),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z422 65),Z4287,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1330,(R (R (R Z5713 u42 42) u103 103) u106 106),Z1330,Z1330⟩,⟨(R u102 Z2376 102),Z6602,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3073 u64 64),Z7567,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z715 15),Z4624,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u15 Z1573 15),Z5994,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2502,(R Z6923 u77 77),Z2502,Z2502⟩,⟨Z3376,Z7820,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z980 4),Z5179,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1862 68),Z6214,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2718,(R Z7186 u77 77),Z2718,Z2718⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z5258 u42 42) u103 103) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1967 102),(R Z6274 u77 77),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u117 Z2745 117),Z7232,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z3934 u42 42) u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1181,(R (R Z5461 u91 91) u103 103),Z1181,Z1181⟩,⟨Z2237,Z6470,Z2237,Z2237⟩,⟨(R (R u57 Z2929 57) u61 61),Z7423,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4360 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1398,(R (R Z5761 u42 42) u106 106),Z1398,Z1398⟩,⟨(R u15 Z2417 15),Z6678,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7644 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z811,Z4728,Z811,Z811⟩,⟨(R u65 Z1689 65),Z6066,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,(R Z6972 u94 94),Z2609,Z2609⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3784,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,Z5291,Z1088,Z1088⟩,⟨Z2003,(R Z6312 u94 94),Z2003,Z2003⟩,⟨(R u117 Z2783 117),Z7261,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4171,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1219 96),(R Z5500 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2278,Z6524,Z2278,Z2278⟩,⟨Z2946,(R Z7450 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z583 68),(R Z4538 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1444 u91 91),(R (R Z5780 u42 42) u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2455,(R Z6819 u94 94),Z2455,Z2455⟩,⟨(R u128 Z3247 128),Z7702,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z899,Z5083,Z899,Z899⟩,⟨Z1787,Z6118,Z1787,Z1787⟩,⟨Z2663,Z7022,Z2663,Z2663⟩,Z3551⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3826,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1126 u94 94),(R (R (R Z5363 u42 42) u103 103) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2076,Z6354,Z2076,Z2076⟩,⟨(R u117 Z2836 117),(R Z7303 u77 77),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4240,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1299,(R (R Z5550 u42 42) u106 106),Z1299,Z1299⟩,⟨(R Z2319 u61 61),(R Z6557 u94 94),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u57 Z3011 57),Z7501,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 (R Z702 u77 77) 78) u94 94),(R (R Z4574 u42 42) u106 106),(R (R u78 (R Z702 u77 77) 78) u94 94),(R (R u78 (R Z702 u77 77) 78) u94 94)⟩,⟨(R u62 Z1518 62),(R Z5914 u94 94),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u128 Z2488 128),Z6908,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3331,(R Z7760 u94 94),Z3331,Z3331⟩⟩,⟨⟨Z941,(R Z5143 u103 103),Z941,Z941⟩,⟨(R u4 Z1833 4),Z6182,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2694,Z7142,Z2694,Z2694⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3868,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1160,Z5404,Z1160,Z1160⟩,⟨Z2207,(R Z6410 u94 94),Z2207,Z2207⟩,⟨Z2901,(R (R Z7359 u77 77) u94 94),Z2901,Z2901⟩⟩,⟨⟨Z440,Z4295,Z440,Z440⟩,⟨(R Z1337 u94 94),(R Z5718 u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2401,Z6618,Z2401,Z2401⟩,⟨(R u128 Z3085 128),Z7576,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u15 Z719 15),Z4651,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1594,Z6010,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6929 u77 77),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3413,Z7833,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z987 4),(R Z5193 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),Z6226,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),Z7193,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),(R Z5264 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1972 102),(R Z6282 u77 77),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u117 Z2750 117),Z7239,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z4126,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1189,(R (R (R Z5466 u42 42) u91 91) u106 106),Z1189,Z1189⟩,⟨Z2241,Z6486,Z2241,Z2241⟩,⟨(R u121 Z2933 121),Z7429,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4384 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1410,(R (R Z5765 u42 42) u106 106),Z1410,Z1410⟩,⟨(R u15 Z2421 15),Z6694,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7648 u94 94),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5063 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6081,Z1712,Z1712⟩,⟨Z2623,Z6983,Z2623,Z2623⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3792,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,Z5311,Z1098,Z1098⟩,⟨Z2038,Z6322,Z2038,Z2038⟩,⟨Z2806,Z7275,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z340 4),Z4180,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1228 96),(R (R (R Z5532 u42 42) u103 103) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2290 u106 106),(R Z6536 u94 94),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7457,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4544 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1470 u61 61),(R (R Z5787 u42 42) u106 106),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2461,(R Z6839 u94 94),Z2461,Z2461⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7730,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z908,(R Z5101 u91 91),Z908,Z908⟩,⟨Z1805,(R Z6130 u94 94),Z1805,Z1805⟩,⟨Z2668,Z7034,Z2668,Z2668⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3830,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1132,(R (R Z5375 u42 42) u106 106),Z1132,Z1132⟩,⟨(R u57 Z2100 57),Z6366,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2859,(R Z7320 u77 77),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z378 68),Z4250,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1310,Z5571,Z1310,Z1310⟩,⟨Z2342,(R Z6562 u94 94),Z2342,Z2342⟩,⟨(R u57 Z3015 57),Z7510,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4580 u42 42) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u15 Z1565 15),(R Z5966 u77 77),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u128 Z2492 128),Z6912,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3352,Z7779,Z3352,Z3352⟩⟩,⟨⟨Z966,(R (R Z5150 u42 42) u106 106),Z966,Z966⟩,⟨(R u4 Z1838 4),(R Z6194 u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2703,(R Z7176 u77 77),Z2703,Z2703⟩,Z3603⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3876,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1164,Z5409,Z1164,Z1164⟩,⟨Z2219,Z6426,Z2219,Z2219⟩,⟨(R u128 Z2905 128),(R Z7367 u77 77),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4311,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1344,(R Z5729 u103 103),Z1344,Z1344⟩,⟨(R u15 Z2405 15),Z6634,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u128 Z3089 128),(R Z7588 u94 94),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u15 Z723 15),Z4675,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6030,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6936 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3420,Z7843,Z3420,Z3420⟩⟩,⟨⟨(R u68 Z1002 68),Z5200,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z6246 u77 77),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2731 53),Z7198,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29379 ok29379)
