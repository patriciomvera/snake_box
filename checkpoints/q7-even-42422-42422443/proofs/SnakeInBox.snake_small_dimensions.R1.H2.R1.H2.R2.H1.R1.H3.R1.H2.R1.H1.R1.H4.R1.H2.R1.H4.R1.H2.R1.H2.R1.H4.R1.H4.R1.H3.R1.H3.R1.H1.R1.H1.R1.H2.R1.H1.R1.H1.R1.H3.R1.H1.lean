import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s33373 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309881) (lf 6789122476433113088020) (lf 90117)) (node (lf 56628003282983) (lf 3624124444) (lf 14765490236) (lf 56628003282983)) (node (lf 5436416071) (lf 126450682740788) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227529) (lf 1022408384944848918) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1006739467) (lf 3359083) (lf 7674593214670058078230) (lf 1006739467)) (node (lf 103915460010125) (lf 1080977167783411740) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 123157785346106) (lf 14027448523) (lf 14027448523)) (node (lf 16175194287) (lf 1022424879364341808) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 139646432673799) (lf 118757591285786) (lf 3422724115)) (node (lf 29140480991253) (lf 117653515976734) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587159) (lf 139654620758136) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800631) (lf 6789068428839538032652) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537319477275) (lf 14362001413) (lf 127554355527716) (lf 33537319477275)) (node (lf 68723570810925) (lf 1144052852273938462) (lf 68723570810925) (lf 68723570810925)) (node (lf 139653010866382) (lf 9298194964217533874272) (lf 139653010866382) (lf 139653010866382)) (node (lf 3178765) (lf 7010438366023221690382) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3227975) (lf 96766955749396) (lf 1204363)) (node (lf 7046766631) (lf 94563637493788) (lf 108864805060676) (lf 7046766631)) (node (lf 14564335817) (lf 113255335444532) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803273) (lf 1022420479841370138) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 104463671476246) (lf 80999653353768227677749252)) (node (lf 97318524510351) (lf 1144031961552699420) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412365) (lf 117661435084876) (lf 53331750412365) (lf 53331750412365)) (node (lf 132506789224625) (lf 124809335210040) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 83417800140907063963435012) (lf 94567060111404) (lf 7969822190140798730272) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855638) (lf 15435874334) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430036119) (lf 8855446073854818779212) (lf 14430036119) (lf 14430036119)) (node (lf 136905775456441) (lf 7674539165976971395084) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 34636831121431) (lf 16644087928) (lf 108862791794726) (lf 34636831121431)) (node (lf 69823216705567) (lf 9371864818334892130348) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709622460577) (lf 1022398488668962828) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277079) (lf 6936696425724523053070) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3375445) (lf 107762072190996) (lf 1105927)) (node (lf 15637881001) (lf 117653515976732) (lf 14765719640) (lf 15637881001)) (node (lf 1663115) (lf 1117019159478976564) (lf 1663115) (lf 1663115)) (node (lf 109412288176133264657432618) (lf 1022425977802244128) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81605370723237347941498886) (lf 3359103) (lf 7674566195271317061658) (lf 81605370723237347941498886)) (node (lf 8781505959783715618958) (lf 1135043453861691420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858316945) (lf 14362001492) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007267) (lf 1022425980218163268) (lf 2007267) (lf 2007267))) (node (node (lf 117657945956486) (lf 9060384820) (lf 107762877497376) (lf 117657945956486)) (node (lf 16644513944) (lf 1080977167783411742) (lf 16644513944) (lf 16644513944)) (node (lf 136904298930391) (lf 9298167932724164952142) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020088513050675347516) (lf 990888684440387596) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 53328528777241) (lf 1144027564110495822) (lf 990900781484392496) (lf 53328528777241)) (node (lf 14161584323) (lf 113261375242286) (lf 14161584323) (lf 14161584323)) (node (lf 134705812644005) (lf 15234859020) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178789) (lf 7010591488410552565774) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1187975) (lf 3408225) (lf 990876590483390486) (lf 1187975)) (node (lf 26941055131661) (lf 16912449564) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 125351037141046) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389500973) (lf 124809335046180) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436088337) (lf 1089564) (lf 101165404979226) (lf 5436088337)) (node (lf 797232803100295312) (lf 1035923578652311582) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5704933395) (lf 131956428636256) (lf 5704933395) (lf 5704933395)) (node (lf 8389566549) (lf 1044959922616074328) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563877015) (lf 123154362794038) (lf 91270471270436) (lf 14563877015)) (node (lf 105015911276715) (lf 1026943867054456862) (lf 105015911276715) (lf 105015911276715)) (node (lf 1663131) (lf 1117024657037197396) (lf 1663131) (lf 1663131)) (node (lf 17114783983) (lf 14765096972) (lf 17114783983) (lf 17114783983))) (node (node (lf 12013838499) (lf 1026943869403299936) (lf 107764488110136) (lf 12013838499)) (node (lf 1026932878649892996) (lf 1026916379263664174) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608413863) (lf 1022407285298987028) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211569) (lf 5682272796012252938260) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3473723) (lf 7674566191972782178324) (lf 548875)) (node (lf 88859811084653856798556166) (lf 113254932398108) (lf 990900782423916606) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 13825065012) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642281) (lf 1022425977131155478) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 3375473) (lf 990888685111476246) (lf 10403029131)) (node (lf 846771849111306380) (lf 123151745450012) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912858267791) (lf 138550948364346) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718415) (lf 124809335144496) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 1089566) (lf 90170691190816) (lf 12013707411)) (node (lf 33538661720085) (lf 139646432886814) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419557713788950) (lf 8855365009061525962828) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114800375) (lf 990873291277369356) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143888187405) (lf 15033171975) (lf 7010591501604692099110) (lf 18143888187405)) (node (lf 12685099180) (lf 102266124582956) (lf 12685099180) (lf 12685099180)) (node (lf 1585320401054597152) (lf 9298240002412830916708) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326221) (lf 5903651735997144842254) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3440973) (lf 101165002326036) (lf 1597587)) (node (lf 3825606697) (lf 1116988373152940060) (lf 1044956072983199812) (lf 3825606697)) (node (lf 1663051) (lf 123151745450036) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 972862188551864346) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112711552835723) (lf 3449251) (lf 108861718052886) (lf 112711552835723)) (node (lf 105015240155279) (lf 1035953265466703900) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434569) (lf 131955086458956) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507124760752) (lf 1022421581634715708) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 83572884127876) (lf 11678031918) (lf 7674692299359418548256) (lf 83572884127876)) (node (lf 31339772813337) (lf 17046683678) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348821) (lf 9150611993433217990732) (lf 53332287348821) (lf 53332287348821)) (node (lf 136904835801273) (lf 6493974566855176880140) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34636696870927) (lf 17046683653) (lf 14765309990) (lf 34636696870927)) (node (lf 69823216607263) (lf 9371954890327439704108) (lf 69823216607263) (lf 69823216607263)) (node (lf 843875) (lf 1022407284762116108) (lf 843875) (lf 843875)) (node (lf 3244315) (lf 990879888481452046) (lf 3244315) (lf 3244315)))) (node (node (node (lf 581639) (lf 3490133) (lf 114359142055956) (lf 581639)) (node (lf 3959808043) (lf 12482723868) (lf 3959808043) (lf 3959808043)) (node (lf 44535388872717) (lf 13690830902) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859787) (lf 1044959918857977888) (lf 1859787) (lf 1859787))) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 7010501423015074758682) (lf 7600842263877932630150)) (node (lf 62125695688745) (lf 918828887084204062) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353741) (lf 16107044948) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023635) (lf 1044959921273897028) (lf 2023635) (lf 2023635))) (node (node (lf 2214797335) (lf 126452897726516) (lf 108862389141536) (lf 2214797335)) (node (lf 1531963) (lf 117653516222494) (lf 1531963) (lf 1531963)) (node (lf 136904298930329) (lf 1026938369496236116) (lf 136904298930329) (lf 136904298930329)) (node (lf 1711436585663037500) (lf 7969822179145682452492) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10625756950164884619280) (lf 125351037140999) (lf 118759067680816) (lf 10625756950164884619280)) (node (lf 1613893) (lf 126455514972206) (lf 1613893) (lf 1613893)) (node (lf 1099005867797004452) (lf 1022405085873045518) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3162407) (lf 103363622961166) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187973) (lf 3514795) (lf 6936696430122569564182) (lf 1187973)) (node (lf 33538393350157) (lf 963882476215304220) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793800333) (lf 1035945568885194806) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523751535) (lf 1022418281623388198) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456911) (lf 112159246352412) (lf 990895282449776666) (lf 11879456911)) (node (lf 1080961228892078224) (lf 1144009971319816222) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728659) (lf 126459138850916) (lf 1728659) (lf 1728659)) (node (lf 7852433461) (lf 1802339) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416458905) (lf 138547391594550) (lf 7231952429390097743908) (lf 12416458905)) (node (lf 855787295844221082) (lf 1144037459110920222) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16980353229) (lf 8855446079352376918102) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 5903624714399380570126) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 1080989262411497479) (lf 1044956072177893432) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 9298122879135705120814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 1022420479438716948) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195187) (lf 990874391325884436) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 7231862348601457147924) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 125351036698652) (lf 990910678028714046) (lf 8486285992611741450374)) (node (lf 7047159881) (lf 15301640244) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404901) (lf 124809334931478) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476787339) (lf 3482023) (lf 7674674279463350894614) (lf 11476787339)) (node (lf 34637904994343) (lf 136347495596060) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893198023) (lf 8855355991966666555450) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 1022421581366280248) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 113258757996574) (lf 7010555469509138186272) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 1080966172666970142) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748119) (lf 1026932871938080844) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 7969669056758351577100) (lf 17114783959) (lf 17114783959))) (node (node (lf 10478020867438799962132) (lf 15301640199) (lf 8560118003799113007142) (lf 10478020867438799962132)) (node (lf 138551150198956) (lf 117659287601196) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101305041) (lf 9298240003512342544486) (lf 15101305041) (lf 15101305041)) (node (lf 3260687) (lf 6936669404126758780942) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106501) (lf 3408207) (lf 990895282047123476) (lf 106501)) (node (lf 11879653543) (lf 112155286732828) (lf 990910678565584966) (lf 11879653543)) (node (lf 13893214411) (lf 1117010363385823284) (lf 13893214411) (lf 13893214411)) (node (lf 909421) (lf 15234973722) (lf 909421) (lf 909421))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 1044956069896192022) (lf 7527046280383705464964)) (node (lf 105015105904783) (lf 1144039658134208540) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418129) (lf 13825114190) (lf 62127843418129) (lf 62127843418129)) (node (lf 958547) (lf 1022435875286089788) (lf 958547) (lf 958547))) (node (node (lf 47832447049751) (lf 425989) (lf 7231979448788838760480) (lf 47832447049751)) (node (lf 66524279119897) (lf 1008918473160097822) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332287332425) (lf 9372062994310682837068) (lf 53332287332425) (lf 53332287332425)) (node (lf 9187586568371679461560) (lf 7969714092754625363980) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10551816850933027094542) (lf 112159246417996) (lf 101166881374256) (lf 10551816850933027094542)) (node (lf 17047216314) (lf 11677384750) (lf 17047216314) (lf 17047216314)) (node (lf 1859747) (lf 1022420478901846028) (lf 1859747) (lf 1859747)) (node (lf 3359007) (lf 990883187016384526) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1630343) (lf 3424599) (lf 127553281785876) (lf 1630343)) (node (lf 12550774955) (lf 13825064988) (lf 12550774955) (lf 12550774955)) (node (lf 12249124497688531386380) (lf 15033172022) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194661) (lf 1022413883442593828) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 8925904903) (lf 7969741122048971030554) (lf 1140973581)) (node (lf 11216124826914795094032) (lf 95661001654302) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353681) (lf 123159664394326) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 124809335324742) (lf 1728691) (lf 1728691))) (node (node (lf 3825410069) (lf 102263507337270) (lf 990910676015448096) (lf 3825410069)) (node (lf 94905178124558541550665754) (lf 136347495596062) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117012018962432152) (lf 1080987063388209236) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980345020) (lf 103363488743436) (lf 16980345020) (lf 16980345020))) (node (node (lf 15033704600) (lf 136347495596039) (lf 7010609525898806263864) (lf 15033704600)) (node (lf 97926090784102505085681668) (lf 139649654702126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 1022431474152505358) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 107761669537806) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253521) (lf 3457381) (lf 7969714098252183502870) (lf 1253521)) (node (lf 97318390292645) (lf 1080976068271767580) (lf 97318390292645) (lf 97318390292645)) (node (lf 990904631520952460) (lf 1144037459110920246) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449927759) (lf 1022425978204897318) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940557) (lf 9060384796) (lf 7969849208440028119066) (lf 14026940557)) (node (lf 3959873587) (lf 112155286732830) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 131956831289446) (lf 48933972254741) (lf 48933972254741)) (node (lf 138555110105316) (lf 5903597691702104670220) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1269787) (lf 13690830853) (lf 990895283120865316) (lf 1269787)) (node (lf 1548349) (lf 1135032458745249822) (lf 1548349) (lf 1548349)) (node (lf 1843407) (lf 9150666042126304673878) (lf 1843407) (lf 1843407)) (node (lf 3547567) (lf 990873291411587086) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 1144039658738401380) (lf 990899682778054716) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 9298167915131978907694) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243941) (lf 1022431474555158548) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473717) (lf 6789095454835348815892) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 7010510426915794632724) (lf 1597573)) (node (lf 1384489) (lf 138546786844700) (lf 7674737355146901635140) (lf 1384489)) (node (lf 15638012103) (lf 16912449588) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915945) (lf 1022407285701640218) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7453250302387237781643) (lf 3424627) (lf 103364159832086) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 1035945568885194780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040714383) (lf 9371954898024021098554) (lf 16040714383) (lf 16040714383)) (node (lf 13577312605488510795824) (lf 1022431476971077688) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220629) (lf 126452897726494) (lf 7969786161343779700768) (lf 1220629)) (node (lf 31339772698647) (lf 688158) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 8486466156383682871372) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164312) (lf 6493947545257412608012) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18144022454295) (lf 16107044869) (lf 103365233573926) (lf 18144022454295)) (node (lf 34638576148511) (lf 131952938975276) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101206689) (lf 9298276037806919712880) (lf 15101206689) (lf 15101206689)) (node (lf 3293461) (lf 990876589946519566) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1155205) (lf 3211601) (lf 990896381558767636) (lf 1155205)) (node (lf 12416524453) (lf 138546787024924) (lf 127556637229126) (lf 12416524453)) (node (lf 13893198019) (lf 1035953265466703924) (lf 13893198019) (lf 13893198019)) (node (lf 909411) (lf 1022418281220735008) (lf 909411) (lf 909411))) (node (node (lf 43432789811215) (lf 3441021) (lf 6493974574551758274586) (lf 43432789811215)) (node (lf 7010555477762724118670) (lf 1144040757645852700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901283135817486237712) (lf 131955220676686) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 1022431477373730878) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279848181766) (lf 112159246352436) (lf 990896382364074016) (lf 84023517546408279848181766)) (node (lf 11511308765289750265880) (lf 1135019264605519902) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103971162662587912732344344) (lf 8855401038958056620110) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1040507) (lf 90169349013516) (lf 1040507) (lf 1040507))) (node (node (lf 18144022470673) (lf 1035940073541779532) (lf 104465416306736) (lf 18144022470673)) (node (lf 1597507) (lf 102266258800686) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 1022431474018287628) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178785) (lf 7969786151448175050766) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335897) (lf 3227993) (lf 6936669408524805292054) (lf 335897)) (node (lf 11745452171) (lf 15301640220) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301387) (lf 16912449590) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389501029) (lf 1022424878559035428) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731789) (lf 95666571690012) (lf 990888685379911706) (lf 2214731789)) (node (lf 132503030849709) (lf 918829986595848222) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906966672) (lf 138552827412566) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121131109) (lf 124809335406672) (lf 8121131109) (lf 8121131109))) (node (node (lf 5973155865) (lf 113258623778870) (lf 127554087092256) (lf 5973155865)) (node (lf 105016045559963) (lf 1080981565829988382) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810635) (lf 1144039658134208596) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902529086) (lf 108861046964236) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2617548835) (lf 1026938369496236039) (lf 990896383974686776) (lf 2617548835)) (node (lf 918844288368394372) (lf 8486430111093989425198) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563297027211302) (lf 15234875406) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440943) (lf 114358739402766) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646745) (lf 3424615) (lf 7305649325995941199894) (lf 1646745)) (node (lf 103915460059277) (lf 113255335444508) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920481182758551622) (lf 112162668904506) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449731119) (lf 15235072038) (lf 7449731119) (lf 7449731119))) (node (node (lf 7674638256168252850316) (lf 131950455947292) (lf 107762474844186) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 442398) (lf 12550824099) (lf 12550824099)) (node (lf 12544308434414017740820) (lf 136355548954736) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147479) (lf 5682263784414951669772) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 13825515598) (lf 104464611000356) (lf 12550627467)) (node (lf 33539064438813) (lf 1135039055815114782) (lf 33539064438813) (lf 33539064438813)) (node (lf 17114603727) (lf 8855464099248444571744) (lf 17114603727) (lf 17114603727)) (node (lf 3227913) (lf 6124994650483552600078) (lf 3227913) (lf 3227913))) (node (node (lf 1026913085091496068) (lf 1135039056419192944) (lf 114361826410556) (lf 1026913085091496068)) (node (lf 8486466157489772093574) (lf 9372062977818008420398) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642343) (lf 15234924564) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473719) (lf 990876590349172756) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 6936696429023057936404) (lf 90119)) (node (lf 56628540153895) (lf 102258473943068) (lf 127555966140476) (lf 56628540153895)) (node (lf 5973286983) (lf 12482723892) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227497) (lf 1022413882503069718) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812045835) (lf 3457387) (lf 91269531746326) (lf 1812045835)) (node (lf 846773498580123812) (lf 1135020364117164060) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912858300559) (lf 126456320278586) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718439) (lf 1022425978875985968) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 9060122654) (lf 14765211674) (lf 1812127763)) (node (lf 33538930286629) (lf 123151745204254) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 139654889193596) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 6936642381429482881036) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 14362386518) (lf 990888686185218086) (lf 15944730714125)) (node (lf 68723570810909) (lf 8855220876281263800364) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 9298240000213807661152) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 7305586271203111387150) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3260743) (lf 7010591491709087449108) (lf 1335435)) (node (lf 3288670245) (lf 1080958476085461020) (lf 990906280384790596) (lf 3288670245)) (node (lf 15638077641) (lf 1008919572671742004) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803241) (lf 1022421579353014298) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 7674728322658879438870) (lf 81000833945388945089052676)) (node (lf 105015240155303) (lf 1026943867054456860) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434573) (lf 123158993305676) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507124957392) (lf 1044959920468590648) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 83418980732527781374738436) (lf 11543814188) (lf 990893083829141536) (lf 83418980732527781374738436)) (node (lf 93696104730988573316399126) (lf 16107044894) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577650839) (lf 9371954907919625748556) (lf 16577650839) (lf 16577650839)) (node (lf 136905641238745) (lf 990876589812301836) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 34636831121423) (lf 16912449541) (lf 114360350015526) (lf 34636831121423)) (node (lf 34638307647519) (lf 8855364991469339918380) (lf 34638307647519) (lf 34638307647519)) (node (lf 1013430876934635680) (lf 1022399588180606988) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293463) (lf 7010483402019495477262) (lf 3293463) (lf 3293463)))) (node (node (node (lf 122887) (lf 3391829) (lf 990900779605344276) (lf 122887)) (node (lf 1400875) (lf 131948911968284) (lf 15571058792) (lf 1400875)) (node (lf 1679437) (lf 1117024657037197364) (lf 1679437) (lf 1679437)) (node (lf 1958115) (lf 1022431475360464928) (lf 1958115) (lf 1958115))) (node (node (lf 113811198713999) (lf 3383707) (lf 7969714100451206758426) (lf 113811198713999)) (node (lf 8781505959233624260750) (lf 1144050653250650140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353743) (lf 15033172052) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007251) (lf 1022431477776384068) (lf 2007251) (lf 2007251))) (node (node (lf 117657878806662) (lf 125353251864628) (lf 7674737335355692335136) (lf 117657878806662)) (node (lf 136351858360472) (lf 1117005965339246622) (lf 136351858360472) (lf 136351858360472)) (node (lf 136903762043081) (lf 9371972923417646891086) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711436586065756220) (lf 96766418878476) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 53328528777233) (lf 117656804573268) (lf 108863462883376) (lf 53328528777233)) (node (lf 13624729795) (lf 11677630510) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 1022398488803180558) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195173) (lf 990893082621181966) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253511) (lf 3440993) (lf 84672461881366) (lf 1253511)) (node (lf 24741897609229) (lf 17046683676) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 126450682986550) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 1044959919126413348) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 229383) (lf 7010609509406131847194) (lf 5436219409)) (node (lf 1080961229026328744) (lf 1080959575597105182) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761491) (lf 136354475212896) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 14496325720) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780629) (lf 125353251864630) (lf 990888686051000356) (lf 10805780629)) (node (lf 105015911276699) (lf 1035951066443415582) (lf 105015911276699) (lf 105015911276699)) (node (lf 120960373571738) (lf 1135039055815114836) (lf 120960373571738) (lf 120960373571738)) (node (lf 17114783935) (lf 127552744914956) (lf 17114783935) (lf 17114783935))) (node (node (lf 11476983971) (lf 1035951068658057312) (lf 990906279579484216) (lf 11476983971)) (node (lf 1630279) (lf 1035923578652622894) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1022408384810631188) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244337) (lf 5903633724897170210836) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 7969714097152671875092) (lf 286739)) (node (lf 127005338443943) (lf 5637390364) (lf 108864402407486) (lf 127005338443943)) (node (lf 7047028805) (lf 688180) (lf 7047028805) (lf 7047028805)) (node (lf 108807751456828358694338600) (lf 1022431474689376278) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476770955) (lf 3408241) (lf 96767089967126) (lf 11476770955)) (node (lf 846773498580074636) (lf 125351037141020) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040730831) (lf 139650460008506) (lf 16040730831) (lf 16040730831)) (node (lf 17114718383) (lf 1044959919931719728) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161191059) (lf 245767) (lf 6789149504627947126816) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 12482723870) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511405016791359471638) (lf 9371873843126332932172) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130791) (lf 81373255860236) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537319477269) (lf 15033491552) (lf 7231952430489609371686) (lf 33537319477269)) (node (lf 138551150198956) (lf 112161729380396) (lf 138551150198956) (lf 138551150198956)) (node (lf 193520556769312) (lf 9372026978707803340900) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162383) (lf 6125012664882062114830) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3457357) (lf 7010609506107596963860) (lf 1597603)) (node (lf 7046832169) (lf 3624304668) (lf 14765555780) (lf 7046832169)) (node (lf 5302231115) (lf 125351037141044) (lf 5302231115) (lf 5302231115)) (node (lf 9150634525732254580904) (lf 1022435873004388378) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112711552868493) (lf 3473785) (lf 990906277297782806) (lf 112711552868493)) (node (lf 131404458762415) (lf 1080989262411497500) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192783) (lf 136353133035596) (lf 62128917192783) (lf 62128917192783)) (node (lf 132506722107568) (lf 1022424880169648188) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10000416900) (lf 1008901983103090734) (lf 7969840204539308245024) (lf 10000416900)) (node (lf 66524279136309) (lf 927853678659469342) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 9371972922318135263308) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521933528) (lf 6936696424625011425292) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 34636696838159) (lf 17046741118) (lf 127554489745446) (lf 34636696838159)) (node (lf 140200551866543) (lf 11677368366) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876195) (lf 1022408384273760268) (lf 1876195) (lf 1876195)) (node (lf 3391773) (lf 87970459942926) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1171591) (lf 3539285) (lf 990910675210141716) (lf 1171591)) (node (lf 3959775243) (lf 1080966172666970140) (lf 3959775243) (lf 3959775243)) (node (lf 12249124497688531386436) (lf 13825065014) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859755) (lf 10738229280) (lf 1859755) (lf 1859755))) (node (node (lf 927837190414786694) (lf 3506559) (lf 90170288537626) (lf 927837190414786694)) (node (lf 62125695672361) (lf 1080958476085461022) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556881) (lf 16643981396) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 15235317828) (lf 2023603) (lf 2023603))) (node (node (lf 3825410071) (lf 131950455947316) (lf 7969930276531855818784) (lf 3825410071)) (node (lf 34638710399019) (lf 123151745450014) (lf 34638710399019) (lf 34638710399019)) (node (lf 1117015867454570696) (lf 1035945568885194836) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104664395965) (lf 990893082486964236) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10625756950164750401552) (lf 126452763508820) (lf 1044956071641022512) (lf 10625756950164750401552)) (node (lf 46734412161093) (lf 131953073193006) (lf 46734412161093) (lf 46734412161093)) (node (lf 1044961022799544484) (lf 1022413881966198798) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227943) (lf 7969849201842958352398) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253509) (lf 3375461) (lf 7010483406417541988374) (lf 1253509)) (node (lf 33538124849165) (lf 1008918473160097820) (lf 33538124849165) (lf 33538124849165)) (node (lf 990906280989769924) (lf 1117010363385823286) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7584211023) (lf 1022420480646676518) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940559) (lf 113258757996572) (lf 103364428267546) (lf 14026940559)) (node (lf 1466419) (lf 3624304670) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 131956697071716) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980582645) (lf 1859804) (lf 16980582645) (lf 16980582645))) (node (node (lf 14563942553) (lf 139647037456438) (lf 990893084097576996) (lf 14563942553)) (node (lf 855787295844155546) (lf 1035953265466703902) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 139103322218701) (lf 8486529212276024311894) (lf 139103322218701) (lf 139103322218701)) (node (lf 3416479) (lf 6124985643284297842702) (lf 3416479) (lf 3416479))) (node (node (lf 55528894308389) (lf 1117018059967332359) (lf 14765457464) (lf 55528894308389)) (node (lf 98531217821735768226848774) (lf 8412724199592309817390) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8781695141208057757862) (lf 1022421578950361108) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375413) (lf 82473304375316) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 990882087907393556) (lf 1138821)) (node (lf 1035920284480454790) (lf 126450682544156) (lf 118760007204926) (lf 1035920284480454790)) (node (lf 13490512069) (lf 15435874356) (lf 13490512069) (lf 13490512069)) (node (lf 136904835916005) (lf 1044959918186889238) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624270987) (lf 3506545) (lf 101165136543766) (lf 13624270987)) (node (lf 26941189316623) (lf 138546787287068) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197967) (lf 9371864826031473524794) (lf 13893197967) (lf 13893197967)) (node (lf 62129454063665) (lf 882806688678707256) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 9060384798) (lf 7231916398394055458848) (lf 12013756563)) (node (lf 34638441930791) (lf 1135009369000722462) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384967) (lf 1080976068271833164) (lf 14564384967) (lf 14564384967)) (node (lf 16577781975) (lf 990874390789013516) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478020867438799962124) (lf 15435874309) (lf 101166210285606) (lf 10478020867438799962124)) (node (lf 16912982188) (lf 123156845821996) (lf 16912982188) (lf 16912982188)) (node (lf 15101304993) (lf 9372026979807314968678) (lf 15101304993) (lf 15101304993)) (node (lf 3195157) (lf 7010456380421731205134) (lf 3195157) (lf 3195157)))) (node (node (node (lf 172037) (lf 3440975) (lf 103364025614356) (lf 172037)) (node (lf 12416524455) (lf 5637570588) (lf 118760544075846) (lf 12416524455)) (node (lf 13758980291) (lf 1035951066443415604) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 1022407286104293408) (lf 893027) (lf 893027))) (node (node (lf 918828891447050372) (lf 3375485) (lf 14765178902) (lf 918828891447050372)) (node (lf 105015105872015) (lf 1080990361923141660) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192777) (lf 117661569302606) (lf 62128917192777) (lf 62128917192777)) (node (lf 958515) (lf 124809335242812) (lf 958515) (lf 958515))) (node (node (lf 84022336846697872777953286) (lf 1089588) (lf 7305766425083811184672) (lf 84022336846697872777953286)) (node (lf 11511025036863824265240) (lf 1026932871938015262) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526963769429) (lf 1080977167783460942) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531562716496056) (lf 990879888347234316) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10551816850382935736334) (lf 963882479503720524) (lf 990895283926171696) (lf 10551816850382935736334)) (node (lf 139650796044462) (lf 918829986595913774) (lf 139650796044462) (lf 139650796044462)) (node (lf 1876069) (lf 1022421578413490188) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 91268994875406) (lf 3408159) (lf 3408159)))) (node (node (node (lf 204817) (lf 3473751) (lf 5903651740395191353366) (lf 204817)) (node (lf 11611234443) (lf 688156) (lf 11611234443) (lf 11611234443)) (node (lf 12249124496039062568972) (lf 15301640246) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389533805) (lf 1022418281489170468) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731791) (lf 8925921287) (lf 91269800181786) (lf 2214731791)) (node (lf 11216124826914660876304) (lf 95661135872030) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609906966728) (lf 125358687682646) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1108019663920054450) (lf 1044959921408114758) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5972893717) (lf 102263641554998) (lf 118757993938976) (lf 5972893717)) (node (lf 94905178124558541550600218) (lf 138546787287070) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187843141784) (lf 1035953265466703956) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 139104597278908) (lf 104463000387596) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 15033704592) (lf 138547391594580) (lf 990895284463042616) (lf 15033704592)) (node (lf 97926681079912863791333380) (lf 8855355985369596788782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 1022435872199081998) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440941) (lf 990900779202691086) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384593) (lf 3506533) (lf 990879889018322966) (lf 1384593)) (node (lf 103915728511147) (lf 1117004865827602460) (lf 103915728511147) (lf 103915728511147)) (node (lf 990906280989720716) (lf 1035953265466703926) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7449927727) (lf 1022431475763118118) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879587985) (lf 117656804573212) (lf 990896381961420826) (lf 11879587985)) (node (lf 3959840803) (lf 138546787024926) (lf 3959840803) (lf 3959840803)) (node (lf 12544308436063486623812) (lf 136354877866086) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023543) (lf 6493893502061884063756) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 13691297868) (lf 103365099356196) (lf 32437673631771)) (node (lf 33539064504365) (lf 1144039658134208542) (lf 33539064504365) (lf 33539064504365)) (node (lf 2089185) (lf 9298239994716249522262) (lf 2089185) (lf 2089185)) (node (lf 3383707) (lf 81373390077966) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414894044227608580) (lf 1135033558861054054) (lf 107764756545596) (lf 88255274414894044227608580)) (node (lf 7896134315035445444742) (lf 9371954891426951331886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755045) (lf 1022435872601735188) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506485) (lf 6936669407425293664276) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 990883187419037716) (lf 1138823)) (node (lf 2751782949) (lf 139646432690204) (lf 7969885260326791331908) (lf 2751782949)) (node (lf 14027399365) (lf 17046683700) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803301) (lf 1022408385213284378) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3473779) (lf 7674701301061115166742) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 1080981565829988380) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781587041621250719886) (lf 9372026955618059157562) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074449) (lf 972878681226281016) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801122323) (lf 131950455947294) (lf 990888685782564896) (lf 46732801122323)) (node (lf 30239992635415) (lf 14362001438) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134471) (lf 8855401037858544992332) (lf 14430134471) (lf 14430134471)) (node (lf 13872496543863466164280) (lf 6789095450437302304780) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18144022454287) (lf 16107217008) (lf 7674701309857208188966) (lf 18144022454287)) (node (lf 69823216705591) (lf 138550008840236) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890961617) (lf 9372081032898448162936) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162391) (lf 84671925010446) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1220741) (lf 3244369) (lf 8560145015501272629268) (lf 1220741)) (node (lf 15637749925) (lf 102258474139676) (lf 118761215164496) (lf 15637749925)) (node (lf 1695947) (lf 1080989262411497524) (lf 1695947) (lf 1695947)) (node (lf 909355) (lf 1022420480244023328) (lf 909355) (lf 909355))) (node (node (lf 43433863667727) (lf 3473789) (lf 6789122479731647971354) (lf 43433863667727)) (node (lf 8781505959783715651750) (lf 1117024657037197340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461164236816) (lf 136353267253326) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811059) (lf 124809335259198) (lf 811059) (lf 811059))) (node (node (lf 83573018345606) (lf 113258623778868) (lf 104464342564896) (lf 83573018345606)) (node (lf 11511308765289616048152) (lf 1144026463994478622) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048106303450790821912) (lf 8412724217184495861838) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007675) (lf 7969741114352389636108) (lf 1007675) (lf 1007675))) (node (node (lf 53328528793629) (lf 1080976069815566412) (lf 7969876242132420296752) (lf 53328528793629)) (node (lf 4765294659) (lf 8264979110216524578862) (lf 4765294659) (lf 4765294659)) (node (lf 107598382910851810972958756) (lf 1022435872064864268) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211553) (lf 990888684574605326) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598057) (lf 3277145) (lf 7010456384819777716246) (lf 598057)) (node (lf 12550758563) (lf 15435874332) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 17046683702) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 1022425978070679588) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 8925904924) (lf 96767358402586) (lf 3288473613)) (node (lf 132503030849681) (lf 927837185984806942) (lf 132503030849681) (lf 132503030849681)) (node (lf 8855446076609906933904) (lf 139652339056726) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121131093) (lf 1044959922079203408) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893333) (lf 113258757996598) (lf 6789149506826970382372) (lf 10268893333)) (node (lf 103916399648939) (lf 1117010363385823262) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810587) (lf 1080990361923141716) (lf 1810587) (lf 1810587)) (node (lf 1720444884832141374) (lf 114358605185036) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 3422855203) (lf 1035945571099918422) (lf 8560145035292481929272) (lf 3422855203)) (node (lf 8412634141899923931268) (lf 8855364992568851546158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777095) (lf 1022399588717477908) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457327) (lf 118756785979406) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646761) (lf 3457383) (lf 6789149499130388987926) (lf 1646761)) (node (lf 103915728511141) (lf 963883575726948380) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920481182758551566) (lf 113262180548666) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194343) (lf 1022418282294476848) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 136347495137287) (lf 108861986488346) (lf 1204243)) (node (lf 12550824083) (lf 112155286749214) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486509076) (lf 138554572243056) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147447) (lf 5903624713299868942348) (lf 8121147447) (lf 8121147447))) (node (node (lf 102264984453258) (lf 688133) (lf 118758262374436) (lf 102264984453258)) (node (lf 68723570860077) (lf 1144046255204073502) (lf 68723570860077) (lf 68723570860077)) (node (lf 1761487) (lf 9298185957018279116896) (lf 1761487) (lf 1761487)) (node (lf 3260681) (lf 6493929531958414721038) (lf 3260681) (lf 3260681))) (node (node (lf 1026915284114751620) (lf 1135043454465704056) (lf 990910677894496316) (lf 1026915284114751620)) (node (lf 8486466157489704943750) (lf 9372080992216517935150) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243913) (lf 1022401787874983958) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522871) (lf 84672327663636) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155659) (lf 3391803) (lf 7010483405318030360596) (lf 155659)) (node (lf 56628540203047) (lf 245788) (lf 990899682912272446) (lf 56628540203047)) (node (lf 7047028807) (lf 1008908577555300404) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738633) (lf 1022418280549646358) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812062219) (lf 3506539) (lf 7010555464011580047382) (lf 1812062219)) (node (lf 792728653582860428) (lf 1144027563506122780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448519) (lf 131953878499386) (lf 14027448519) (lf 14027448519)) (node (lf 16040911055) (lf 1022431476434206768) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 3624124421) (lf 127553684439066) (lf 10134659219)) (node (lf 33538930286613) (lf 136347495350302) (lf 33538930286613) (lf 33538930286613)) (node (lf 47834326425623) (lf 927853679062138956) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 7231790286609372577804) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537051025429) (lf 15033171973) (lf 96768163708966) (lf 33537051025429)) (node (lf 68723570745373) (lf 11543150636) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332287299617) (lf 9298194966416557129828) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244301) (lf 990874390923231246) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3342663) (lf 7969822183543728963604) (lf 1597579)) (node (lf 3825541157) (lf 11677319196) (lf 8560226106682844512324) (lf 3825541157)) (node (lf 15638143177) (lf 1080977167783411764) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063176) (lf 1022425977399590938) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 107762206408726) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 1080987063388209180) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523155985) (lf 125358016593996) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507124957360) (lf 12348842040) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 83418980840614172431630340) (lf 1080958477495304236) (lf 101165807632416) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 16643981342) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 8486529206778466173004) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641238713) (lf 84671790792716) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 17044242358287) (lf 16912523388) (lf 8560262118987189125158) (lf 17044242358287)) (node (lf 69823216672815) (lf 9371873825534146887724) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859683) (lf 1022401787203895308) (lf 1859683) (lf 1859683)) (node (lf 3326231) (lf 7674566188674247294990) (lf 3326231) (lf 3326231)))) (node (node (node (lf 188423) (lf 3424597) (lf 108861583835156) (lf 188423)) (node (lf 3154485291) (lf 138546787041308) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921925) (lf 12482723894) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958091) (lf 1022435873407041568) (lf 1958091) (lf 1958091))) (node (node (lf 783705509597364358) (lf 3408255) (lf 990879889286758426) (lf 783705509597364358)) (node (lf 1450033) (lf 1144052852273938460) (lf 1450033) (lf 1450033)) (node (lf 132505178595473) (lf 15301640276) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007219) (lf 1022435875822960708) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 125351036878855) (lf 7969885240535582031904) (lf 1253401)) (node (lf 136351858360472) (lf 1135020364117164062) (lf 136351858360472) (lf 136351858360472)) (node (lf 136903762043033) (lf 9150666037728258162766) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436586065690684) (lf 7010591487311040937996) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10625473221738958618640) (lf 123154362794068) (lf 114361021104176) (lf 10625473221738958618640)) (node (lf 14161600707) (lf 117659421818926) (lf 14161600707) (lf 14161600707)) (node (lf 134705543946405) (lf 1022399588314824718) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260709) (lf 101164599672846) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384583) (lf 3473761) (lf 6493974572352735019030) (lf 1384583)) (node (lf 33538393350181) (lf 927853678659469340) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 131948912214070) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 15235055652) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 1105948) (lf 7674692296060883664922) (lf 9731956877)) (node (lf 1080961229026328720) (lf 1116988373152940062) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134467) (lf 138553498501216) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 15235481688) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393365) (lf 126452763508790) (lf 96768029491236) (lf 12416393365)) (node (lf 105015911211163) (lf 1080987063388209182) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 1144046255204073556) (lf 15101305037) (lf 15101305037)) (node (lf 17114718399) (lf 5534689832924518449166) (lf 17114718399) (lf 17114718399))) (node (node (lf 12013854883) (lf 1135030260460388448) (lf 114361557975096) (lf 12013854883)) (node (lf 56630687948871) (lf 1144009971320127534) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 1022413882368851988) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260721) (lf 6789077440436839301140) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548883) (lf 3522875) (lf 990879888884105236) (lf 548883)) (node (lf 127005338427555) (lf 117653515780124) (lf 990906279982137406) (lf 127005338427555)) (node (lf 5973352521) (lf 14362001460) (lf 5973352521) (lf 5973352521)) (node (lf 108807751488355205487591464) (lf 972859989528608790) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624254603) (lf 3441009) (lf 6936804516513626652694) (lf 13624254603)) (node (lf 1433647) (lf 126450682986524) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 7600977394952135344186) (lf 14027448463) (lf 14027448463)) (node (lf 16040714415) (lf 15235153968) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403111059) (lf 1105950) (lf 7969741125347505913888) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 918836583665713182) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419007622332438) (lf 963882476215369804) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130775) (lf 5682272791614206427148) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537319477261) (lf 15301640197) (lf 7674674288259443916838) (lf 33537319477261)) (node (lf 16912982202) (lf 113261241024556) (lf 16912982202) (lf 16912982202)) (node (lf 193520556703776) (lf 9298276031209849946212) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211535) (lf 6493947546356924235790) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 7674692292762348781588) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 102258474123292) (lf 8560226107782356140102) (lf 7046897705)) (node (lf 5167996995) (lf 131948912214068) (lf 5167996995) (lf 5167996995)) (node (lf 9150666052579047833768) (lf 124809334964250) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 774698310208405636) (lf 3539321) (lf 114359276273686) (lf 774698310208405636)) (node (lf 131403519221903) (lf 1117018059967332380) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412305) (lf 138552156323916) (lf 53331750412305) (lf 53331750412305)) (node (lf 974965) (lf 1022425979681292348) (lf 974965) (lf 974965))) (node (node (lf 10201768068) (lf 1144009971924451374) (lf 990895282852429856) (lf 10201768068)) (node (lf 66524279136297) (lf 112155823800350) (lf 66524279136297) (lf 66524279136297)) (node (lf 48934106603545) (lf 9150621000632472748108) (lf 48934106603545) (lf 48934106603545)) (node (lf 1121531563521933496) (lf 7010483400919983849484) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551816850933027127318) (lf 17046757502) (lf 7231952435987167510576) (lf 10551816850933027127318)) (node (lf 12819316910) (lf 927837185984856110) (lf 12819316910) (lf 12819316910)) (node (lf 1892579) (lf 1022413881831981068) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 90169483231246) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1237127) (lf 3359063) (lf 118757188632596) (lf 1237127)) (node (lf 11745468587) (lf 1116994970222805020) (lf 11745468587) (lf 11745468587)) (node (lf 12248998395249496195084) (lf 688182) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1663147) (lf 15235022880) (lf 1663147) (lf 1663147))) (node (node (lf 927837190347636870) (lf 3539327) (lf 6789149501329412243482) (lf 927837190347636870)) (node (lf 62125695672337) (lf 1116987273641295902) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579089) (lf 16912449620) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859795) (lf 1022431477910601798) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 136347495333895) (lf 990906277968871456) (lf 5972893719)) (node (lf 34638710399003) (lf 125351037141022) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008925627905540248) (lf 1080981565829988436) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980541660) (lf 101164465455116) (lf 16980541660) (lf 16980541660))) (node (node (lf 10805772432) (lf 126452897726548) (lf 14765391920) (lf 10805772432)) (node (lf 55531042054213) (lf 136351119769646) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003056068993060733092) (lf 1022420479036063758) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260711) (lf 990896381156114446) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384581) (lf 3391845) (lf 7305631311597431685142) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 1026932871938015260) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 936861435992506508) (lf 1035951066443415606) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584210991) (lf 1022421580158320678) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715085) (lf 5637373957) (lf 7231979445490303877146) (lf 10805715085)) (node (lf 3691421747) (lf 102258474123294) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369429) (lf 136354743648356) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712114405) (lf 15571116136) (lf 16712114405) (lf 16712114405))) (node (node (lf 14564139161) (lf 12483338298) (lf 101166076067876) (lf 14564139161)) (node (lf 846779546229620890) (lf 1080989262411497502) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 138553499295948) (lf 9150611998930776129622) (lf 138553499295948) (lf 138553499295948)) (node (lf 3449251) (lf 6789068429939049660430) (lf 3449251) (lf 3449251))) (node (node (lf 55528894341157) (lf 1135032459349426276) (lf 127555697705016) (lf 55528894341157)) (node (lf 118211393167559) (lf 8486511175887282241582) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 1022424877485293588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391797) (lf 5903651739295679725588) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 90169885884436) (lf 1204357)) (node (lf 1035923583082487942) (lf 131948911771676) (lf 14765506622) (lf 1035923583082487942)) (node (lf 14027399367) (lf 16107044916) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803303) (lf 15234940950) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476885643) (lf 3359091) (lf 7010609507207108591638) (lf 11476885643)) (node (lf 34637904994319) (lf 139646433132572) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040714439) (lf 8265069188806141919290) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510992464) (lf 1022424879901212728) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161240211) (lf 123154362794014) (lf 7305703374689027883040) (lf 14161240211)) (node (lf 34638441930775) (lf 13690830878) (lf 34638441930775) (lf 34638441930775)) (node (lf 16577667287) (lf 1135019264605585484) (lf 16577667287) (lf 16577667287)) (node (lf 2039929) (lf 82472767504396) (lf 2039929) (lf 2039929))) (node (node (lf 10478020865789331144716) (lf 15436128358) (lf 7010609516003201613862) (lf 10478020865789331144716)) (node (lf 1564735) (lf 125355869110316) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 9298276032309361573990) (lf 15101272273) (lf 15101272273)) (node (lf 3227925) (lf 7674539167076483022862) (lf 3227925) (lf 3227925)))) (node (node (node (lf 303109) (lf 3457359) (lf 7305766418486741418004) (lf 303109)) (node (lf 15637749927) (lf 125351036878876) (lf 1044956073117417542) (lf 15637749927)) (node (lf 1679563) (lf 1080987063388209204) (lf 1679563) (lf 1679563)) (node (lf 893003) (lf 1022408385615937568) (lf 893003) (lf 893003))) (node (node (lf 918828891648401540) (lf 3391869) (lf 127553416003606) (lf 918828891648401540)) (node (lf 131403384938639) (lf 1117019159478976540) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192721) (lf 123159127523406) (lf 62128917192721) (lf 62128917192721)) (node (lf 974947) (lf 1044959920737026108) (lf 974947) (lf 974947))) (node (node (lf 84023517438318590189256710) (lf 1105972) (lf 7674701306558673305632) (lf 84023517438318590189256710)) (node (lf 11511308765289750364184) (lf 1080976068271767582) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 66526426865737) (lf 1135020364117213262) (lf 66526426865737) (lf 66526426865737)) (node (lf 1121530463204868280) (lf 87970325725196) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1318945) (lf 1008918475777507404) (lf 103365904662576) (lf 1318945)) (node (lf 17047216302) (lf 1008901980485500974) (lf 17047216302) (lf 17047216302)) (node (lf 57731139018789) (lf 1022424876948422668) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490079) (lf 7010555459613533536270) (lf 3490079) (lf 3490079)))) (node (node (node (lf 335889) (lf 3178841) (lf 6493947550754970746902) (lf 335889)) (node (lf 11745452195) (lf 14362001436) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531337228) (lf 16107044918) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584194637) (lf 1022420480512458788) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473615) (lf 1105925) (lf 7010555466210603302938) (lf 3288473615)) (node (lf 97318524526761) (lf 837765192095219742) (lf 97318524526761) (lf 97318524526761)) (node (lf 8265082710607389065360) (lf 131955757547606) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007157) (lf 15235334214) (lf 2007157) (lf 2007157))) (node (node (lf 3825475609) (lf 1089590) (lf 1044956070567280672) (lf 3825475609)) (node (lf 105016045559987) (lf 139646433132574) (lf 105016045559987) (lf 105016045559987)) (node (lf 1117015867454455960) (lf 1080989262411497556) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2089087) (lf 107761535320076) (lf 2089087) (lf 2089087))) (node (node (lf 123156108083344) (lf 138547525812308) (lf 103366441533496) (lf 123156108083344)) (node (lf 97926681115941660810297348) (lf 927837186387722286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798918) (lf 124809334865934) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457325) (lf 108861181181966) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646737) (lf 3359079) (lf 87970996813846) (lf 1646737)) (node (lf 97318390292621) (lf 1135019264605519900) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 1117019159478976566) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 1022435873809694758) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027071633) (lf 125353386082332) (lf 104463939911706) (lf 14027071633)) (node (lf 3959840787) (lf 139646432870430) (lf 3959840787) (lf 3959840787)) (node (lf 12544182333624451366932) (lf 138553901154406) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523817079) (lf 7674485122781442850828) (lf 8523817079) (lf 8523817079))) (node (node (lf 10404098780955983101962) (lf 13691314252) (lf 990896382632509476) (lf 10404098780955983101962)) (node (lf 33539064504349) (lf 1080990361923141662) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101255887) (lf 9372062999808240975958) (lf 15101255887) (lf 15101255887)) (node (lf 3178761) (lf 5682272792713718054926) (lf 3178761) (lf 3178761))) (node (node (lf 774711505958748292) (lf 1135033558995271782) (lf 990900782289698876) (lf 774711505958748292)) (node (lf 8486430125394151096454) (lf 9298185929530488422446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 124809334915092) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522869) (lf 7010456383720266088468) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 91269397528596) (lf 1204359)) (node (lf 3288670247) (lf 11543085084) (lf 990900782826569796) (lf 3288670247)) (node (lf 14564270277) (lf 1080976068271767604) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899593) (lf 1022413882771505178) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42333143965709) (lf 3506547) (lf 7969849206241004863510) (lf 42333143965709)) (node (lf 97318524510375) (lf 1117010363385823260) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 113263388508236) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 1022435875017654328) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46731190542357) (lf 136348502523934) (lf 96767761055776) (lf 46731190542357)) (node (lf 34638307581975) (lf 15033171998) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134423) (lf 9371909871923351961676) (lf 14430134423) (lf 14430134423)) (node (lf 13872496543863466033208) (lf 6936669403027247153164) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 34636831121435) (lf 16107233392) (lf 990896382766727206) (lf 34636831121435)) (node (lf 34638576082975) (lf 139649520484396) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709890961569) (lf 1022395190134030348) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211543) (lf 6493974567954688507918) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1351813) (lf 3260753) (lf 104463537258516) (lf 1351813)) (node (lf 12416589993) (lf 442396) (lf 14765654096) (lf 12416589993)) (node (lf 13893197963) (lf 1117018059967332404) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 1022421579755667488) (lf 811051) (lf 811051))) (node (node (lf 81604190059559036492267526) (lf 3506557) (lf 6936696432321592819738) (lf 81604190059559036492267526)) (node (lf 8781442908838841073806) (lf 1135039055815114780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085573325) (lf 138552290541646) (lf 123709085573325) (lf 123709085573325)) (node (lf 111830139851395718072385586) (lf 1044959920871243838) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963853893275631750) (lf 113258757996596) (lf 7969876233336327274528) (lf 963853893275631750)) (node (lf 12416516248) (lf 113255335444510) (lf 12416516248) (lf 12416516248)) (node (lf 103972048137830297584074776) (lf 8486511193479468286030) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072701) (lf 91268860657676) (lf 2072701) (lf 2072701))) (node (node (lf 53328528793625) (lf 113258758045774) (lf 990899681972748336) (lf 53328528793625)) (node (lf 13356277955) (lf 9297996778346138517550) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 124809334849548) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244321) (lf 96766553096206) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 7674539171474529533974) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 16107044892) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849541) (lf 113255335444534) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693613) (lf 1022431475628900388) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 9060122652) (lf 7010591495007622332442) (lf 5435957261)) (node (lf 132503030833321) (lf 95663149137950) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609772716176) (lf 125359358771296) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121131061) (lf 15235416144) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780631) (lf 8926167094) (lf 6936723459416915230756) (lf 10805780631)) (node (lf 103916399648923) (lf 1135024762163740702) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728715) (lf 1117019159478976596) (lf 1728715) (lf 1728715)) (node (lf 1720444884832075838) (lf 990910674673270796) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 11208532131) (lf 1135024762902249558) (lf 104465953177656) (lf 11208532131)) (node (lf 1026930679425286276) (lf 9298086850338686091310) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777063) (lf 1022401787740766228) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522863) (lf 14765113358) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7379454317793767374980) (lf 3506535) (lf 6936723451720333836310) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 1008919572671741980) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920480632667160590) (lf 12482936890) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114734831) (lf 1022420481317765168) (lf 17114734831) (lf 17114734831))) (node (node (lf 1543675923) (lf 138547391594524) (lf 990906277566218266) (lf 1543675923)) (node (lf 31339638579237) (lf 113254932594718) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 139654083887216) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 6051198665889813790732) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236565) (lf 1089620) (lf 1044956070835716132) (lf 18143888236565)) (node (lf 68723570860061) (lf 1135043453861691422) (lf 68723570860061) (lf 68723570860061)) (node (lf 2089175) (lf 9371972933313251541088) (lf 2089175) (lf 2089175)) (node (lf 3293449) (lf 6789077437138304417806) (lf 3293449) (lf 3293449))) (node (node (lf 1026915284316102788) (lf 95660598870044) (lf 118759872987196) (lf 1026915284316102788)) (node (lf 1646665) (lf 442420) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 1022405086409916438) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227961) (lf 6125039689778361270292) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 286731) (lf 3440955) (lf 7231844334202947633172) (lf 286731)) (node (lf 88858040197222780681601030) (lf 112155286552604) (lf 107764890763326) (lf 88858040197222780681601030)) (node (lf 5436416069) (lf 13690830900) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 1022420479572934678) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9597722763) (lf 3285391) (lf 7674638250666331865110) (lf 9597722763)) (node (lf 846773498580123788) (lf 117653516222492) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 131405666967751) (lf 136351925076026) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911023) (lf 1022435874480783408) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 245765) (lf 7010501426313609642016) (lf 10403094675)) (node (lf 31339638464533) (lf 138546787041310) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788998) (lf 8412643151291691417676) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986667575) (lf 7674512144379207122956) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025421) (lf 15033475168) (lf 6936804525309719674918) (lf 33537051025421)) (node (lf 139100906021037) (lf 11543167020) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556769360) (lf 9371981942711529554020) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260685) (lf 82472901722126) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3375437) (lf 990893083023835156) (lf 1335443)) (node (lf 7046766629) (lf 1080959575597105180) (lf 990910678431367236) (lf 7046766629)) (node (lf 8560262142083443769540) (lf 1144027563506122804) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063144) (lf 1022431474957811738) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 81000834017453136398098436) (lf 3424633) (lf 990900779739562006) (lf 81000834017453136398098436)) (node (lf 131403519221927) (lf 1144037459110920220) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412361) (lf 126457528238156) (lf 53331750412361) (lf 53331750412361)) (node (lf 1085498367650955440) (lf 15235219512) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 83572884127876) (lf 95666571739182) (lf 7010609512704666730528) (lf 83572884127876)) (node (lf 31339772813353) (lf 16912449566) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 8855464088253328293964) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 6125039685380314759180) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 34636696870935) (lf 16912539772) (lf 118758396592166) (lf 34636696870935)) (node (lf 69823216672799) (lf 9298167914032467279916) (lf 69823216672799) (lf 69823216672799)) (node (lf 827491) (lf 1022405085738827788) (lf 827491) (lf 827491)) (node (lf 3162395) (lf 7969714093854136991758) (lf 3162395) (lf 3162395)))) (node (node (node (lf 319495) (lf 3473749) (lf 990906277163565076) (lf 319495)) (node (lf 3959791659) (lf 139646432886812) (lf 3959791659) (lf 3959791659)) (node (lf 42336231399437) (lf 1008908577555300406) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958059) (lf 124809335013408) (lf 1958059) (lf 1958059))) (node (node (lf 927820697673220230) (lf 3441023) (lf 87971265249306) (lf 927820697673220230)) (node (lf 62125695688749) (lf 11543085086) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085556937) (lf 15435874388) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023651) (lf 124809335308356) (lf 2023651) (lf 2023651))) (node (node (lf 1677910037) (lf 126452763508788) (lf 990900780410650656) (lf 1677910037)) (node (lf 136351858360472) (lf 1144027563506122782) (lf 136351858360472) (lf 136351858360472)) (node (lf 136904298930377) (lf 9372062995410194464846) (lf 136904298930377) (lf 136904298930377)) (node (lf 14020088513050675347516) (lf 7231952416195958210572) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 87046200935750735069642768) (lf 125353251864660) (lf 8560262124484747264048) (lf 87046200935750735069642768)) (node (lf 8338874188302428700867) (lf 123156980039726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099005867797004484) (lf 1022401787338113038) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3309861) (lf 990895281644470286) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646727) (lf 3490145) (lf 6789122477532624715798) (lf 1646727)) (node (lf 26941055082509) (lf 112155823800348) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 139646433132598) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211047) (lf 1022413883576811558) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715087) (lf 112159112134684) (lf 7969840201240773361690) (lf 10805715087)) (node (lf 1080961229026295952) (lf 1135002771930857502) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1728707) (lf 139653010145376) (lf 1728707) (lf 1728707)) (node (lf 7852564533) (lf 127558584336488) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877013) (lf 131950321729590) (lf 6936804524210208047140) (lf 14563877013)) (node (lf 855787295844221098) (lf 1135030259721961502) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16980386013) (lf 1144050653250650196) (lf 16980386013) (lf 16980386013)) (node (lf 140204243271870) (lf 5682263785514463297550) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 8338730055520019054755) (lf 1035953267547095140) (lf 118759604551736) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 8855401021365870575662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 1022418280415428628) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309873) (lf 7969669061156398088212) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 87970862596116) (lf 548899)) (node (lf 783718705347707014) (lf 123151745007644) (lf 114361960628286) (lf 783718705347707014)) (node (lf 7047094345) (lf 15033172020) (lf 7047094345) (lf 7047094345)) (node (lf 108807751488355205353373736) (lf 1022435872735952918) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403045515) (lf 3457393) (lf 7010591492808599076886) (lf 10403045515)) (node (lf 26941189349391) (lf 131948912214044) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405666967695) (lf 8265060181606887161914) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762097385646) (lf 1022420481854636088) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013723795) (lf 112159246352414) (lf 91270202834976) (lf 12013723795)) (node (lf 93091568007182266614972436) (lf 927843783054671902) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14564384979) (lf 1008918473160163404) (lf 14564384979) (lf 14564384979)) (node (lf 17114783975) (lf 7010438364923710062604) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537050976269) (lf 15301910628) (lf 990893084231794726) (lf 33537050976269)) (node (lf 138551150198956) (lf 11543412780) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101305049) (lf 9372063007504822370404) (lf 15101305049) (lf 15101305049)) (node (lf 3244303) (lf 6789095451536813932558) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3359055) (lf 7969840197942238478356) (lf 1089541)) (node (lf 11342766245) (lf 426012) (lf 114362497499206) (lf 11342766245)) (node (lf 5167996939) (lf 1080981565829988404) (lf 5167996939) (lf 5167996939)) (node (lf 9150666052578913616040) (lf 1044959918455324698) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 918813498284261508) (lf 3187075) (lf 118757322850326) (lf 918813498284261508)) (node (lf 105015105904807) (lf 1135032458745249820) (lf 105015105904807) (lf 105015105904807)) (node (lf 62128917192781) (lf 139651667968076) (lf 62128917192781) (lf 62128917192781)) (node (lf 958563) (lf 1022431477239513148) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 8925921332) (lf 103364830920736) (lf 1237015)) (node (lf 66524279136281) (lf 963882476215304222) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769431) (lf 9371981929517390020684) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521802424) (lf 7674566187574735667212) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10551816850933027127310) (lf 927853682484691020) (lf 990893084902883376) (lf 10551816850933027127310)) (node (lf 139650796044462) (lf 1080959575597154350) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859779) (lf 1022418279878557708) (lf 1859779) (lf 1859779)) (node (lf 3522845) (lf 6936723447322287325198) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1368199) (lf 3408215) (lf 14765162516) (lf 1368199)) (node (lf 11611234467) (lf 13690830876) (lf 11611234467) (lf 11611234467)) (node (lf 100344827885064449117683724) (lf 14362001462) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130857051963562) (lf 1022408385884373028) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1187857) (lf 9059926021) (lf 7010510430214329516058) (lf 1187857)) (node (lf 11215841098488869093392) (lf 1135001672419213342) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353737) (lf 17046683732) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859763) (lf 1022435875957178438) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 138547391594548) (lf 114359947362336) (lf 2214797333)) (node (lf 94905178124558541550665770) (lf 131948912214046) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454570648) (lf 1117010363385823316) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980541628) (lf 990895281510252556) (lf 16980541628) (lf 16980541628))) (node (node (lf 123156108083344) (lf 131950321729620) (lf 127555160834096) (lf 123156108083344)) (node (lf 55531042086981) (lf 138550143057966) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 1022425976594284558) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309863) (lf 104463134605326) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646725) (lf 3424613) (lf 7674566193072293806102) (lf 1646725)) (node (lf 90673421238057828838834188) (lf 1035940071326973980) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990906280989769868) (lf 1080987063388209206) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8523735143) (lf 1022424878693253158) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456909) (lf 5637373959) (lf 7674701303260138422298) (lf 11879456909)) (node (lf 3959857203) (lf 426014) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 139653278580836) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 5682236762817187397644) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969822190145161576596) (lf 1080966174076698682) (lf 7010609514903689986084) (lf 7969822190145161576596)) (node (lf 855786745484361882) (lf 1117018059967332382) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843415) (lf 9371972927815693402198) (lf 1843415) (lf 1843415)) (node (lf 3514795) (lf 7010429358823966933006) (lf 3514795) (lf 3514795))) (node (node (lf 88253503491431971867082756) (lf 1144039658604183652) (lf 104466221613116) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 8855446057362144362542) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 1022425976996937748) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 6493947549655459119124) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 6789149498030877360148) (lf 1335429)) (node (lf 1035923583015338118) (lf 136347495153692) (lf 127556100358206) (lf 1035923583015338118)) (node (lf 14564270279) (lf 16643981364) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404841) (lf 1022405086678351898) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624369291) (lf 3391859) (lf 990895282181341206) (lf 13624369291)) (node (lf 34637770711055) (lf 1026938369496236060) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893165199) (lf 1008908577555513402) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510992432) (lf 1022425979412856888) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7748434236364146507923) (lf 125353386082334) (lf 7674638256163890004000) (lf 7748434236364146507923)) (node (lf 65425170178103) (lf 13825064990) (lf 65425170178103) (lf 65425170178103)) (node (lf 14564384919) (lf 1144026463994544204) (lf 14564384919) (lf 14564384919)) (node (lf 66527500640313) (lf 5903651734897633214476) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10478020867438799912972) (lf 15436144742) (lf 990895283255083046) (lf 10478020867438799912972)) (node (lf 34638576148527) (lf 126455380754476) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272225) (lf 9372063008604333998182) (lf 15101272225) (lf 15101272225)) (node (lf 3277077) (lf 7969687072256372719630) (lf 3277077) (lf 3277077)))) (node (node (node (lf 565253) (lf 3490127) (lf 7674701299961603538964) (lf 565253)) (node (lf 11879653541) (lf 136347495333916) (lf 14765572166) (lf 11879653541)) (node (lf 13758980235) (lf 1144037459110920244) (lf 13758980235) (lf 13758980235)) (node (lf 892971) (lf 1022413883174158368) (lf 892971) (lf 892971))) (node (node (lf 1171471) (lf 3416479) (lf 6125039693076896153626) (lf 1171471)) (node (lf 131404458745999) (lf 1135033558256893980) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553310987325458780586000) (lf 126457662455886) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 15235252284) (lf 974931) (lf 974931))) (node (node (lf 84023517546404981246148614) (lf 112159112134708) (lf 7969849211738563002400) (lf 84023517546404981246148614)) (node (lf 94300641405253634983526424) (lf 1117004865827602462) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426865689) (lf 1144027563506171982) (lf 66526426865689) (lf 66526426865689)) (node (lf 1024123) (lf 7231862344203410636812) (lf 1024123) (lf 1024123))) (node (node (lf 18144022470681) (lf 1035940073407561804) (lf 990896383437815856) (lf 18144022470681)) (node (lf 139650796044462) (lf 1135002771930923054) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280644) (lf 1022425976460066828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522847) (lf 7674638246268285353998) (lf 3522847) (lf 3522847)))) (node (node (node (lf 598033) (lf 3211609) (lf 6789095455934860443670) (lf 598033)) (node (lf 12550791339) (lf 15033171996) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 16643981366) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194605) (lf 1022421580024102948) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957263) (lf 9059942428) (lf 7674638252865355120666) (lf 5435957263)) (node (lf 97318524526737) (lf 11677319198) (lf 97318524526737) (lf 97318524526737)) (node (lf 8855378520966094717072) (lf 136353804124246) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389599349) (lf 1022435876628267088) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972959257) (lf 112159112134710) (lf 14765260832) (lf 5972959257)) (node (lf 105016045559979) (lf 1008923970718318622) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810643) (lf 1117018059967332436) (lf 1810643) (lf 1810643)) (node (lf 1720444884832141422) (lf 990900779068473356) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 123156108083344) (lf 1008923973335646294) (lf 7674701319752812838968) (lf 123156108083344)) (node (lf 125907571876035) (lf 8265069182209072152622) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 1044959917650018318) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522861) (lf 990906276760911886) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384601) (lf 3408231) (lf 6125057705276382412822) (lf 1384601)) (node (lf 95119232770189) (lf 1144026463994478620) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 1144052852273938486) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 1044959919260631078) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027202705) (lf 126452897726492) (lf 7674728324857902694426) (lf 14027202705)) (node (lf 92484965266054652776169490) (lf 102258474139678) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12544308436063486623764) (lf 139653412798566) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147495) (lf 78074720927756) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627475) (lf 13825064965) (lf 8560145024297365651492) (lf 12550627475)) (node (lf 68723570860085) (lf 1117019159478976542) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114603735) (lf 8486529217773582450784) (lf 17114603735) (lf 17114603735)) (node (lf 3211529) (lf 5903633721598635327502) (lf 3211529) (lf 3211529))) (node (node (lf 8412490009117514285188) (lf 1144040758250029158) (lf 108864268189756) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 9298194936729743179822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498665) (lf 1044959918052671508) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424567) (lf 7674539170375017906196) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 990888684977258516) (lf 1597575)) (node (lf 3825541159) (lf 918828887084204060) (lf 8560181070686570725444) (lf 3825541159)) (node (lf 15638012101) (lf 1144026463994478644) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899561) (lf 1022418280818081818) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42334217805837) (lf 3539315) (lf 990896381692985366) (lf 42334217805837)) (node (lf 105015240155307) (lf 1135024762163740700) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523156041) (lf 13690896460) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507191877809) (lf 972878682836893752) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801187861) (lf 139647037456414) (lf 7010591498306157215776) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 15301640222) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577650887) (lf 8412724216084984234060) (lf 16577650887) (lf 16577650887)) (node (lf 136905775456473) (lf 7010456379322219577356) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18144022421519) (lf 16643981317) (lf 104464745218086) (lf 18144022421519)) (node (lf 69823216705583) (lf 8855355984270085161004) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890896033) (lf 666609717308719116) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227927) (lf 6789122473134578204686) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1613957) (lf 3342673) (lf 990899680093700116) (lf 1613957)) (node (lf 15637815465) (lf 5637586972) (lf 127557308317776) (lf 15637815465)) (node (lf 1663171) (lf 1080990361923141684) (lf 1663171) (lf 1663171)) (node (lf 614443) (lf 1022424878290599968) (lf 614443) (lf 614443))) (node (node (lf 81605370651179753903570950) (lf 3539325) (lf 7010483408616565243930) (lf 81605370651179753903570950)) (node (lf 8781505959783715651726) (lf 1144046255204073500) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178595533) (lf 139651802185806) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023669) (lf 15235268670) (lf 2023669) (lf 2023669))) (node (node (lf 963853893275631750) (lf 8926167092) (lf 990899680899006496) (lf 963853893275631750)) (node (lf 16644513960) (lf 1008919572671741982) (lf 16644513960) (lf 16644513960)) (node (lf 103972048137830297449857048) (lf 8855446074954330406990) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1711436586065756268) (lf 7674638245168773726220) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 53328528793617) (lf 1008919575289135182) (lf 107763951239216) (lf 53328528793617)) (node (lf 13624713411) (lf 112161863598126) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644037) (lf 1044959917515800588) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277089) (lf 6936804512115580141582) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1106053) (lf 3375457) (lf 7969687076654419230742) (lf 1106053)) (node (lf 1417261) (lf 16643981340) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1008919572671742006) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 1022435873675477028) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288604689) (lf 229381) (lf 990893083426488346) (lf 3288604689)) (node (lf 132503030833297) (lf 963865983540641822) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 126458870415456) (lf 5839167571) (lf 5839167571)) (node (lf 8389566565) (lf 124809335472216) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393367) (lf 117656670355510) (lf 7010510435711887654948) (lf 12416393367)) (node (lf 103916399583387) (lf 1144031961552699422) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728667) (lf 1144040757645852756) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529086) (lf 118756651761676) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476967587) (lf 1144031962157006934) (lf 990899682509619256) (lf 11476967587)) (node (lf 1026932878448541828) (lf 1008901980485746734) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805324288167) (lf 1022405086275698708) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178801) (lf 127552879132686) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138699) (lf 3309929) (lf 7305658333195195957270) (lf 1138699)) (node (lf 103915728511117) (lf 1035941170838618140) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858300615) (lf 117660227125306) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 1022421580829409328) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812111379) (lf 138547525812252) (lf 114359544709146) (lf 1812111379)) (node (lf 31339638579221) (lf 5637586974) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 138555109113976) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800663) (lf 6493920523659648335884) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236557) (lf 1106004) (lf 14765293604) (lf 18143888236557)) (node (lf 33538661785629) (lf 1144050653250650142) (lf 33538661785629) (lf 33538661785629)) (node (lf 2089167) (lf 8855473106447699329120) (lf 2089167) (lf 2089167)) (node (lf 3326217) (lf 6936651389728249266190) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 3489906716) (lf 1044956072446328892) (lf 1368103)) (node (lf 4899528773) (lf 5637586996) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642341) (lf 1022407285433204758) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277113) (lf 6493974571253223391252) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p33373 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb641c951918cfa1d9a8adc03d007e456c8c885b523154e9633d85e8a74716ac9d1487990f222a441953a38dda186c2e353a1912221c29cfcb0b273b0e9c622539b87362be23bcc8a10ef201729b5c05d26d607ba9ccc86f115222e29cbd37526e61cba9cac8550f3722bc3cd53938a9201f29b9c16926e5225e45b88970d794e469c88b8906ee2e129c8c37b0702300a9c7c05d0ef222843f182d0a71b071c9bdd37b0f3d14fe29f81232717215c3c9c8b10f2514fe204853ea7134ddc3bb485990b222849c3c7bd03954e1607e8134a587058409d4783a5861e0a9c1c4d100f91fde45487f6a7031b9c44cc8a911321af23f6c8b70fd94dfe4508858a6fb1ee43c5c8af0f154dee45087bca6f321ec40452e38e06141c97185d4907320e49bbc8b10f054dd60b5937381e601f29b8c4210e554dbe3c188b10f394db602e81f126d71f0c3bb53698a7e1dee02e877b10b527c642c88a1107527be4f789f100f94d9e075807ca6cb05b403e536385b24d8634082bea6bf4ce42b1864f09d2139c129824f00594d760dd858ca6b70bec17c9304a6171a2c98553598e1e1a0c3b353578e760e6c43353378e0e4cda428c8a910a14d564348836a6a705b411e935181ee01f29a7c81110194d360cd90fea6971fe443dc89110f54b7e39d839b25bd4d2646088030eb31ce43ac86b9069d4d1e93a88b2a68b01ec174534387ca3b529a0d2fd0c9d4cfe45b8860a6030eac345864f0ac2110421f930106dd20be461882ea5cb16a4972533d8dfa19bc3ab533b81d2031a980c2f926014ce632486cd0ac54cde0988322a66b0f942ea53338cc6027c9395331813e0f3c2295307897e126a924c1d306da492417c82fb260d1e9e45787a6a65f1efc996c77b00b9074e326825b04ba074a3fec8a10ff9200642e8800a65719a43ab532991061902993c43b26294c9609880bb03614c8e39b86ff0eb51dae3b588b4a643095c327443d887a21423aec7390eb94c7e12e817906d94c7603a8079039d4c6e33a875c90cf1c043ad476f8ede219a98cc10d02854c3633487010ead153e29485088a971984986875685cb152c03c854e85c70b9403982e2a62f19dc39c8701074a1d6298ac67f0c9d10f645488c6887310f421c802ca6271ce437e866f0eb117662d485d8a62316b434283f10e2617b2987c43125691d2632f86e10e914c363ee8744a6170eac3b348818b5a16c410847738ee622043205309a5720a0c16c8210a60f110421f802ca60b10dc219802ca6070e1c141530185f600b297fd2e9118d4bf62d785b100594bee37f8756a5f322ec415c89110554bde2b58750a5eb1a5c979c8b5116e222a978d24d11114bbe33492ed8e721d62975c5ab0dde17223eed2d711811dc63b887dc8fb31f64974c8a910f14b9e1248298a5cb0f942ec52e390f6224442952e181de0b9a96fc2f1069d0a3e31b863f0d320a3c23d52dd89be141a3abc7390ead4b6e46088c3104d4b6606680cb011e039c0749111210a066486a52d7918622ca3edc8910fb54b563ed8891119104f606680cb004201c409e52d3841e1a1c10952d1809e083c3439290a59f0ce402e87ff0ef7221c3bd52cd877a0fd2153c04f0bba0a9c10852cb807a08bc0ee81f8a59303cc0eb52c7809e08c4151820e815b00e413f80aca58b1e4c961c8b10f754b0606c81c48217042c08486d2825b00ec096514b8b321aa28a2c50f0a2a1b4a8a1d143228a10048a55143880610348a152bf8076059403e451f8bc2106428f52bd8b5a178c32752bb83ba07da95cc231045e0a0a248c49107860fca923d247256e0fe41fb8485077a11aa95bc413082a11aa923c491248d4ad6128864ea5671a14958c4310c9d147e027851e824f041c09352af84520cca956c17b06ca4aae2b0864ea553041c0b28126a54f4a5405792a5849a4a8e21a864e8a3f084c01583f68a37147c28d86d2a54305a40e6529f80a2106403e529da2b21a4c8a7529b84fe0ba294cc28125294a5e1419295807202b23e1c8b10f854a3e027928ea52308bc948529382d20752948c04f03ba084a001c2a300054a3e109801700f9000e0278231042900060048003000201741f38775103b22bc40e4805898e01f23d9c805116e1eca946c77311661d1a945c39d017606ba944c1ed06fe1db2943c6ef0e9d4a1639c8701074e1d7a941c42300f94a0637087390dfe137c93fd27f0e8e22cc3b98803112a0d3c31e86bca4ff18cc31b86bd069e22644548806a4fb0414095476d879e1b9404f85a70b7a21bc3b687d31052495431f8452a4f701c42a65279905a19043b78884a4ef137c2948506a4eb230c40144d9a4c6161a269c4d300ea1362939c4a10856114292ac66324a949462d386e70cba4942938c5290b0d49be2d585c6a4db1e7c450878ea4d710d42b15269886a1d4c933c6c30ac5499620e872aa4c7493442f5261826206b292fc6e30cc20e043a052578e72495a92ec73902e6495e92b877311661d0c35686b30eb60d4492dc8c524b322dc40252578e72200c46083510d721d6a92ac09f04dd494e177834ea4a307b42de43418942161a19fc34100ee0cfa927c3bd08261bb41ee524d91862302925c76f119549262b186d106d9074e2b184e709d200b20e8c1d100e2074a923c3c307f5491621583e508f1189e038807705d11896312807b0c4d) (ReplayFast.packedGroup 6 0x20443fd47f590221fd23ebc8110fad1ede40887b68f5f20443d7484990d22122416c86910591ed643487b48f5b21a43d6488f91224ca243fc891111d211645488a68fdf22a43f7481b91522112407c80f103520fe407883e904b203c412485d90ba21fa3f3c85d0fcd1f3e42e87ce8f8f21743e342f791620bda40ac8b11029004645780108f9322bc3e446bd913e1af2442c89d0d791fa644d86bc8eff225435e4641910a190217bc7e905ed01763bf805c8efb1df402e47778eee01723bac77500b920364068811119a4bb298dc73926350d3e39d834e86a31cec1a8473f8e6e1cfa3a2c7370e8916e62d385b88b77169c2dd45bd8b4e16f2944c66325114f6e02893daa7af012c9eb52c3809a4b0a99dc04b26754e962d693a4a6c709349b142a784620a9a968c22f25a14b4e02792d2815b03bc05652cd80a24b32981c25126054c660269318a7d319d497d449180a2124295dc22f25754aa601d92a88a3f08d428f41278076049a9efc0892531083e027820e8423013c1084213809e084a10bc04f042d0fde02883f687f701441fd43f580a20fd21f9c05107e50fe602883f8842b013c10a41f7807a07da934c56924d102ce01c80b2815f00e405741e78b62079a1e3c5af078d04ae01d812a8193012c06440cd809603322f6c5ad0bd949f601d927c827f013409f4143809a050a0a0c04d0281032e02580ca818b012c06240c78096031a058c039016102d601c80b4825300ec094413b809a04ea2e4c5ab0b9117362d585cc8bd716b42f545e98b5a17a22f3c5ad0bcd07d601e81f483fb00f40fe41f9807a07e20fdc03d03f50f6e01f83da87b300fc1ec43df807e0f7a1eec03f07b90f8601f83e0a4bf1cdc92f45cb8b56172a2e7c5ab0b9d4f3602593de9103013c440524f807e493a79cc26904ca3ce23b4c3a9279900463b4801097cf2f9c0988ae2a7cf031404893e58126193a9f1d1ab0d26468a9f0ccfb179e0b1c5cd43c587ee16bc1e286d281331b4c08b8098a49744bc8fc858523f902663258098888f054c01b84468133192404c92fc906f12042c884d48ebf1ce433a847b0ebe492c41b53df81d6120c9eb53dd849a03ac07882bd25220a129edc47f07860fd29ecc6c10d8e1caa9ebc093018d4f56025804f05794f4e2d585c90e5a08e48c452d58cee02ec94292d505354f46376861b0e554f3e32e81ed04d94f3633986fd0ebd4f2e2d8864b03f20a129e4c5a70b5236129e3c42b094211ea9ddc2df09894ede7e78293233d171e37692650b8d4e4e86d817f1e851cd6814817d21c11cce39986bf0e694cfe0b581d6a51f151c9c94f2382fa0624791528d82c2057c39752538a8a14928c4c72b206f1cb40b6833ca06b3dbc81b8477206943168629073034a3ea28bccb2719ca06ec53051618cfe12fc35444c58cfe1314354515f901a20449dd453f8e6e14fa83cc5a90ce61c1483c48b5a67e22d283cc2050bad41de36f86590e831cdc3a043af8b5a4f1a02fc05f12650e2e384919080bf0ebc9da89a5007e4e8c01e898f12460e040f6838b075e017c4d588c18e124c2a02fc3af04ae4ed402f918900be01ac03683af007e4e8c4c793b5124607b419e895504ae01a401e806f22f245b41899161276e4a3c36286150e59017e035806d134a0ebc01f93a3131e4ed449181ed067a255432c86e300d2005402f803d00de04ec83b88c10b5a394c6ff928f0632393a83bc909002a01ac02f813b12aa169c0348019007a01b4037870b0e1a265494783f7130619bc098907720f24a142e988c9274216e2460c3af1212269401f93a3131e4ed4491895507021964371873722be26543379285251a23023eac8910fa9462636593b6a2bf1a0430a85e905464b5a8aed17320660c1c8ea43af92660ebc2d689951252017c036888100d600ec01e8955067a08147348de3060e393a4bcc1831c2d0ebe1d789328e8f42e47ff81831e510ebe4d2803f2746017c00b806d041e4f1c4bc87470eaa01ac036833d00be005c107803b007a0ebc494896d12aa26541cf820522b91d1e3a3898ea2bb462480c830722bd1d1e4aa8929132a081432c805f00da005c10786e3007a1d1c49181ed22c11d1e1d287010cee1cdc01c803d04a20a241b887471166230c460875e92f301ac0348979135615cc0ea497992f226ac85bc7091ffb0eb48c847438e6e1d0a793c24924a525e602f806d002e083c9e389a5007e4e8c0358015007a263c49489ab12aa2654384867d2322081409d897912460e040f6839322b925e6484803b007200f412892b505120d644708979130e06ec85b8f2703063ff24bcc05f00de15dc2bc8983092225e409883e520fd4f1e30a870b27494336866901702fa442a9e2c2730c9d4f0e96b81ff058a0a629e0d00f277f3cd40c190c6a69319fc26186a8a5af1854795c67b0d493c7696b9348906b224441a488390063cac0c190bc900705f40c48f1c8a7f4a34401444789e214fa222c65b0dce169c39d824905de0d3c40188091186224443588830b6e190422384451b714ef639d8249072e0d3a9ddc8cd26254ee6185887190e222443f8438b871645ca9dbc39306cd4ed601c803d27670b64437c24d05091f4e43788a90fa54ec632386a8a75f1f6c40453ad843639da9c4d38900b94eae02e9389014d4ea633f84c30d4523f608f88fca74f)) (q (ReplayFast.packedGroup 6 0xe9c89d83b506ae51c228dc57b06e2393462a83a7297e44ec46288cb076a0d541ab876b0ede1d0c2c686d50dae193c369851b056e1c348a48fab08ee3512725c55b0a9e392aa82c2fb06d9392e99b81d1225e431c39c8c55074e1c04a5f913b118e232c1da876f04ae162c1b682eb05f6392ca4d812b1132403c2768185151d52be2a78cfc915302ec1d4949905da22a446388cb0fde1ed4186831903612ebea578baeaa0714a408f950189be13daa7fc0ed016953f60ae8140a9f7039c06554f98f261e72a7bc6850c9d53d633b92ec9f4706947d154f3823e0c322a7c5730a9d53c61b782fb0285153e670933718aa53c409887070a9e3322a78c57d19a9533e54d8d4d023e30ba2a7c529299e153aa77c227265953b667e9499197153ae36b8742a9d30e149ff54e789be14229ffc6e127fd5396294858aa9c7196c69c54e18f0e1e5aa6fc07105cd537612b836e85ef0bdc3bb54d9a65a5362a6dc6f50eb5536642d853aa9af12848a74d71a9ae35342998d70a9af14bc2948d60973f19e45cf54d58dd61caaa69c3870e9d5346086813ea99f162c41e885ea99b0bb419054cb87423212a64c6f5294d53060388128985b1ba4a608c2ca98f07a42dc54c58d0a1c4c1f885e6a98707b437385b8a9831b9461d54bf874e219aa5ec3a90eb552ee1d486770eb952e63708742a96f1bac39754b5849a0a1aa59c24d057d52c6126864ea95f307433c8c249a730f3c2de4be7835e06b40988be7017634e2a56c35d0da54cde0dd8a5c8ffb081499b47e38872193a19dc7e30ffa0ceaa55c6e12953197ca53c73f0fba1d6aa52c8431189528e38986d2a943210c427549f8cc21cfaa4ec70b0bd9526e37186e1185950ce371943297b74a14a4c867717b5524e17686e32925526633a92848a1304c42958508a92f14ac279549582620f94286534b8e0a081483c934b063d524e2d487051131326e1cc8c9aa9230e0c3718742a91f211438e509d8332067484e548d8c661cfaa45c6d70dc23582a44c77f11654cbe99781c4a78f01dc2aa4679817619e49e3548782621c1c2a7c4df0a9d52161788350a90705840a054818fea1af2a3fc233042951f60398077039d4d060bc817706ca4d02a3dc07503a951e603884dca8ef05cc1a8547582ba04eaa34c67526361284a3493c6a8e71e4c3bb54718d1a193aa37c4df09e551b61ac83b0913f0e8444f546b84a20d9aa34c1a30b19519e12b83b485ff206c422889909ee0bfc38e5465918a1dac39f54638cb21b7c39f546181220332a2fc08b2529517645e87ad03252186430858aa8b71b4ca2cc3c107b1515e3ee8756a8ab14bc2c5443d887a1422430c86110be1dac92694538e7e18c43ab4847879e196c37284df09e6211c42093a1107a16dc28394518bde0f8c2f3544f8fba1d02a26c1e103e9512e08f838309f21d04a24c8491179511e1de83f2a88b4f9c2509443a70a22f2a20c1990a1150fe32d85290dca137c1e784f3089620ac423543d81763f12a1dc56b0e9950e60cc90a0a86f453c8a484771f5550d611a820ea8670e0c3a054318dc24f9aa17c3d1101e0172a16c6ef0e9950ae20b84190e5550a642688a2a84f454c8a4850320e950963b5884e8b8f18742e354238e720e8417792ed112e2312a10c08f0189507e3759335084a1cbaa0ec76b1149506ea08872aa8330434a0bc15f0275505601483f4a82705b42aa5411848218a2a07c6d90be61c6aa06c23d0679502e15f82c104aa084aa04c7e70ef9501e0b28128a80b023c0665403821604a2a00c5f3254f196c95353ff8cc21d029fec3cf24554fee1e7852909be1b9427953f9826e4fde3cd8774a7eb1bbc93752d58e1a01dc2a2873325aa1cba9f9c08f26754fc604780c6a7df17bc9f6c5270e654fae279884910e54f9e32f873ea7bb15a43a6489d894222729e5c0eb01954eae07a81cea70b1dbc2c353739f5606847c353358dd61cb2994c23f0c514c26086813aa6031b6c2998718a5c71df43f382d2a5ab1bb431452a7879e16da419c83310a2141a94dc0e9019549fe1de83f6a4bb14ac38c525380624eaa923c25726010a3e33c828e8a971cdc2a552458e6e49fa793c04b27cd0b5e16b93dc918716ac9e548b78b524b8a458c04f261122be01c92a691530e8c96a45c78b56171a453c7032669228602892468edb198c3b6489f86fa497244ec67124891da639c8768906f116441b48038316200a44dc73b1e4d22560229384912308f49b948878e1a494a43ac15f067904f6026813c90cf1ce4433486d81de4a6a1a9c73b06a516de2d385b6824300cc09045d58b5217520f8c03503e107be01a81ee87a700dc1e943d1806e0f421eac03707a9029601880a4814300c405040a38062028a053c031014d04de0228136826b011409a4139808a04e2099c045026504960198124817b010c05e40c18086030205fc043017d08260238208840f011c10341f3806a07ca091c03302450fa602483e887cf01241f343eb80920faa3adc7390eb5175e2d485d68f5722dc3d54843916e210a434c8b710d91dfe461877e909b230c43a483d918621323d8c8c30f61206644388188f9b221c3e647c5910e1f123c3c8870f0d1f9644387e48f23221c3c84823910e20f2410c8871045205e45088168f9722843e5479f91421e7a3cac8a10f29204645088208ff7) (q (ReplayFast.packedGroup 6 0x7224f5cdd913b355d40a145cd9fb6011c7d980491faa35147e895e32522147c7d685cd1fbe16d44e489d90a5627aaaf1c51f2bc6057c39955e3827e147c01387332bc308cc10955df820a056c09f55dd8bc2179439555db83ba07d2aecc0ef2529575e0fc92cb047617a2a1ac5ed286a179aaeac5cf047649baac7c6d92b1d574e07780f708d9574626680ed08dd561629986f52b0a162aae7c69f0c9d5736079933ea91f523c46355cb879e567aae4c70125d9515e33a9456ab8f1baca6955c58cf6185435153d38dda186c9e955c3a89e1d5aae0c4c90d45229e2d488a6ab7f1b442ab855f03a60dbaadec73f283a1c62addc027041d55561139554ab731bac9ee55b782be0502426c84d116556d645d887f0d2956ce2af9248a70f1de49c355b18bde1a52ad7c5ff0e3156b618185b8a56716b495955aba49a4cf2ad4c23705c1569e06d82cf01421f869bb87e0ab4b1fb445255a3a5da18ec1a744ed8fde211444c830d09da1c72ad0d59d08a5567e2db844b2b3b20b4439526587c2107c932559b847607f2accc41f07c1565ea03872eab2b0f949f488c9106a11e2ac9c6690caa12bc34a5591848e0d3a930c3a724c15626098907491175624464486990d2222aa85d50b118d563e2ff85b6a98f4e84a63558d82d64eaaac5c37d0e89562643f8696ab0f1b8c1bb8740ab0b498c3ab5583a5e21d5aac0d2f10d2955fe370873eaafb188c02f807caaf71c8c38f86d2aaf30c1c0f75577827e55d6088810f0da555ce04380e5252a02bca8c80c52ae310c434694b0aadf13c4ab6c0fd024955ae322846ca93b18a4a4e862eaad31184327556781c220ec25b84752a3155960af82330685558e95883d88f931f24103828d01895586326846eaabf1a6c327555d8312048a42cc0ff02fa048a02cc05b00b2015442c8538aab710642f092b107e91e9641287a4aab301c40575557860e13c46155555808e00d40ec85fb04121f243e087750c0207c23c4c3d1101e1e22aa9c07b00f20cf2aa8c0710aa5553e23384dcaa9b03c426d54df80ee537a005c1330016081aaa5c2e7047a08fc399554988320fe29b6c64508dd1e9e07f87a68bf700d42fd85f126d9551e03d807309b55516394862caa870434961554181da4cfa97ac65325e954fe2028778aa7b01ec173553b8c9a0a0aa9cc45b0c9d54de1128035008a052c99647e990f61fa2a9ac1130da554ce07e812283c307840fc45c18476009c08585c103f154c6117820eaa5f170c317552d82420014050552b89fa1532a94c7290685549e2e183dcaa4b03fc0c18122aa47121429083f2aa43022405747998f8e1e62a8fc3bd1a8a184c1ee478d810202fc05193770f19547609094f902691ea604080c082eb040c0ba81350f3e1ea2a8dc51307e51e9e04180a102ea1e9c3c05519810e03940634759a49a49d43ac55178e761ad4404c88f101223243ac46b58d6a1aeca8ad2ed24b60d3aa89c08b01e202baa7bc23703f14bd697a873e887310e4a7b551181e64a4aa87c5c307c1543660c8b9b06e63222a85c8450e3554263bf88a2aa0f1ae41a754ed81aa034c88b54d782ca0d1aa67c085017d52be07080d71f3946ee2068407237552ae0198037006a4042a4dc40d1db551ee7678e750ba63b82a33c0e905523c9aa25c7c70ef94c963be885d0c1d4c8e03c807b0689392e0398e4aa51750743a1527f8dc6512a725c0710689353603c83449a8b104c93f4d1b908a231a684c1d903dd30be13e81f6983b0de45174be787ba11aa5edc38314390d4e1ce824925161ecc1a94bd38e02529a5d1d2630b192e6665484a119712e0e1b6946706d122a6a5383a718a9153e1c286610e8906ce0d9856719c206cc2a7855b0ad24cdc52e88a906e20e1c6548cd5199230545cc86e9023e14a426f809f09ee065c3d7884a91534a1c28d8ca9199230545cc928919d5146e128851b29a5153e0d985670a9e156c2ac857b19c2159c2b48cfd09a6074499b8b8311520e1c5d18e4d18aa2f4c12b864f0cca4a14464882b19724ccc5cc4bd398aa0ed41d3913a97474cdc6898c1d023e431c807927d025604b483a802100e206940638faa91534cdc5c19287195222a412b836d0d8a534c5e98ba3225d2f4ea6b8c24975f059c0964ba386fe2e62454cc55076a22a45cfc25106d52e0e54094d714e1289e0b5947b0a9922a65ed88c9106a289c0dd8bdb118a1eac464883510562ebc5138b8306fe22a4999809f1a66047c0cb48a986fe2f4c6898d09048a30b44544b8397462e7c5c14a27950229c433c8a268a371b141b641b38ab6153c28d85930aca15c42b78cfd19f629745f38cd519921b8426f8c550dfe32e4654842b0cbe0e9ca7681311192231c46288cb105621443b587b50a1a1d0c0c6818108a211dc0d94be798aa0e9c3808be706e230bc68d88c50ed6526c3a14d1b874e4c8a617cd4d2956346a5f3cc55074e1c046178be704ae0db417d81430256351483490030262533a6a2c383182930be53894ab151d2f9e62a8bdb11961ed4462876b074e2f9c6a28c2f29361d0431b865f17a6344c6848c1d1153047c4544c2f98aa0e0c1c28185030e392c17d8c2f028604ac0988fe29c970db498f8251019a02cc5d18b8301763bc26a2ca8115364c94513451ba95e33ec67081d10aae15642a793371c96146c2c08e4d18aa) (ReplayFast.packedGroup 6 0x2240be8e309d8b17ec16e86a49a9716bc2d583dd0e2a16b42d881f90c56352c7628e5f1dc216d46624d4b8b5a16ac38a862b0a5e4cdc1a3815f15663bb46a4c5ab0b5a352c2f98d4893132744b0581c10e2a16ac2d689892a9d2ace36386cd0b5a16bc292848507e927460e087150b5616b455989892bda2744aa7d33f03ae01e403b862b266f3bb477287171d4d2ace0e087152bfe2acc38a85ad0b5618942fd8eec9567190c2d585ad0d461aa416e84250c5517ee2fd85ab0b5a33c42f98cea929b16ac2d68935956617cc55545fb8b5616b42fc85ff19d1169699b8b2285ab3b642c28ede83830b54afb894d2bde0704b0495f50b5658342d2898f0ad225cc4be83cf1d951696aac8a5303820b54afa95f7129a1b0436395ef2c1a17ec39795590b4a188c52e954f0b56296449a95ea8b4b28bc2d58a590dce0e1c52482ef0e7623942d68a5b0a4e1694360807d0a8a294c52a870309be1dfc42084f3079e57ae9ee8a4eaab30b54afa894d2bee57bc0e0960d0bf61b04363872f175e37e4aac8e4d2bd6302aafcc5ab0b6208ec0fc55eb8b5616b40c4817d2bd657e4314823b1cca0c1c75355f98c8616ac2d886230d5207e413f8e65060e36baaf5c5ab0b62553c31186a103f2230c23380af0112387c1838e18aa9f192c2d585ad0c524ca4aa7823b05095566afa86c12bee1b1c16a894d2bde0704b0685fb0e5e2ebc6fc95f705aa2534af7811f1c9a06ec5774935895e0f3c76145fb8bf60074031893511ca04a46fc811f12fd17ee120872900fa4afc6fc85fb14a64f8e76584f11dc917ee2fd8e4c93231234a8c45fb831205f4aff8dc11c62119c0449558838357dcafa894d2bde0b5436386430c9616ac2d686c104be1cb4395961100f601940368219046608f411c95f92c1a57acaa78e4d1cca3b2c77685b5132233ac6748a590382070c2fd81d927c6399a6f6c11f079e37b2b08d5f70d8e1b048c4494d80d227444a68e4cac1f0b7c354494d80ea583476582d50b5616c403981f92c16399403489d12bee57fc5d78df9129a28bc52c83070b6a3a9c3948eec929b0b54afa806913a2582caff8baf1bf205f44a6560d8b5616bc1ee560b80d201cc07880f7118558269b884252bfd581e42e877cac0b16b42d7851307ed57beaf695eeac074ddc05048db91b6237403e55f7abee297ab00c673088957fe7728edd0b0a3932afec6430b5616bc35186a51dda09ec73285b51d9657ee231841b07b557deafb82d4abf30b7412086a4abef074472681bb164957d6360874cabe70c646fe4fd180763f42af8ce631bee0c1c75155ed80d201ac0eb4abb8b5616b455acaad157617c455a55e582ca04b2ac0c5ab0b5a2a3c54685f11515559620d80f108ca1372a0fc8c524b20d42a04d5812679457e0dd8b18939316ac2d6806700ca18a244dc39f22be226a16acce305aa272273fcdbd031237d25b1ce530b6a3a524c4cb6302d201a40eb42d585aa09fcaf695650d821d3436386430c9616ac2d68989266a507c73f8629046a0aecafb4e7f8c8616b42d886a901e2119c05780872966085caf84989981e09fc14089870c86192c2d685b104be2d8c4c486a50c461ca4afa8213057526262d68cdf0b5633744c4898519c217c473f93711d7f03c4aa74e7f8b5616b4776872928220ff475f8e7f1c6e39447428e87074203840f5815703931de40e44ebf9d7e390c72e8eb91dae037ca044ebf81c6393475f8e651dca50261cf81eb02ae3af6a0482ce85ab1b1caf295ed2aca0b5475e898b2be53af64c385ab0b5a01cc46182df2652337466f8ce1178e17c41cf8ebcabe70b54ab295ed130e192c2d685b12bea57acaf995f78d8e4cd4af69565046a57c2af5c16d00fa08f4af555f58d8e16b42d886c127b21cbc12095f3842257c62d68cdf178e31441cf82051cd957be36386c116c64cfc39742d5abda1b1c2d585ad0d8257c416a95eeabe3190c32585ab050a4b2c15d55ef85b24ca48c455ed8eaa0e1c1d855eb84720a12af4c6292311579e07884d4abcb01e403d833d283d4dc636386c108464dc2a15c6c70d8250aaaf1c23903f1575e71c8e33060e377aab2c38719012d8e4e8929296af0b6435249c9870e320452b8ce3139205cc5ab8b690d8e16ac2d685af0d822d84adc857d0afe2cc493283fb16960f3c7604b5796d216b45b1857d0afe2d5c1f28b3ea55f090419e4fd1820e022497e4fad8b5616b44f5c07900ee18a24e8c07301e603b446149c98d821d344a6c55b1c61251607b84da8ef71bbc3a945e58cd21bd49764519808a14647c345e38ef614e22e6c77d10024aba2e2c3bd07b914660248fd50a42146228fc81910b5146628c80471f6601247ea851f1fbe17347ed85c500f201ec209813f1fa2009c08282131ee6178c27889d10e2e0d147e245c58b9a3f6c0248fd5008e3ecc28f8fdf028614640248fd50052009c08283f71ee6178c28c80471f6655947e2871713a2253427883071fa23eb42e283dc8bc701247ea80471f66178c35f924f0dda575c7e88fad09e216d44e445cd80923f540238fb30a3e3f7c28c8161082e04fc2a88105249e1c9c3768f731fa23f149658fad060e16d44a24519808e3ecc0248fd51bb217340b08519082e04fc01495750bca0fda2e6c5cd009214847ea45cd808e3ecc0248fd50b9a17944f541c98f7a)))) (q (q (ReplayFast.packedGroup 6 0x1baca1d57038d861b243975701882a0fd2b66c16303995546b4281032d990b0603a955085730b0432382b8a4c3231492c94848f6f49843db88cd25095bfe9ac86288f6b22ec9d085bc835f1ed40d756fd81ce4fc2b38d67129a2158a3dac7b511955bee012802909ce05ec2b156f981da5bde0449294adeb194cac356f38dae570a45bc3e50be622daa99c1472a6554d6290813e90b74cb442d853c98631c5c1838c30822b0454a9a56f181020344051400f801e07c2b77c07700e60732b76d539015d5bae01b8407265957b6af680a2add3105c03e5687810a5a1ab4ac17f006203840a49694aa471054a9156e7882a12241f956e5892e54629c5c123271614ea1f5c3eb104a0172b71c16906795b8623280aeadbf160c0e856dd8b260742b6dd32d0f7e071ab18c0f12c615b6624680eb018d5b5e2cb81d0adab020cb5856d3882e05ac28985970a994e260c1808301ba4e24b5856d18b3a073ab67c7a507d15b369368132ad9705ac247552982da54a2b64c5e104255b1e0c196aead8b107c1ee56c388320fdab60d26f03f15afe23480aead7b05b439484250aa1578eaf181c4ad7703b405756b989fa0502962c121258a0712b5bc0ed25295ad61de841307b15ace23284d4ad63037422480a2ad5f020c05156ad88020f9a9c6c14903324e3409a56ab848201f2b54c16b01ce0752b53c8010f455a9604080d1017d5a8e30d86a4ad43021c07280aea53f08ec94f569f81124a5ab4ec1072cd954fe024953ead37005400e807cad33004c00d807cad2f01c403a8554ad2b01140cc932ead2755d49615691877e0f6aa8dc421090a546ab47c00501455a3602483bb285d21660a78858ad17022c046864ead13170c1ed5527883e549aaedc22f2bb55a1e23b80bead0b0694a67564d80665932b41c03302a61034b26568181ca4a52247c03901da01f2241c483091e193a40fc3ff07760f9c1e88815103d59fe15082ad0c9d59f607f8307024159ee03b80790bc218b2a97c41f2a5d59e62c981ceacef01d403983dd2ceb00ac0fc567382464e2c29c56718a3a044409f566f89264f5a064c3f907f601d401280c8acdb059c094527b80ea49eab35c24104721722b34c49727e1072606f81c8accf4b1409156658826125ca23528381ee4a0ab31c2a50422008c0645661806e10249964a03810a02f2401c8031df2060478149fd9436280c1cf89fc83831b040e0874eac9359240c681811b49597e141828901de02bab2ec5031c25596e04792fcacb338ac2c28e26acaf594c517562f8c9658ba9cfd39f1916316c1cc8b28a73f4e7c1cd83a115f159562c28e9caca758dc7298e8f0612379ab28c0d31ba158be1449643050d560627895809d93377c0a98e449aa717e46a94d2d828e03f40994c3d8bf233a261dc5f11a5930e62d585ad187230f42fc8c3a9d873b0c76484071db54eb6b1793ad1cc534261848d08ac9f055c0a78df2ac9b4cb43cb8122ac97039404380c4ac9338840bf8db0ac8f00f401c8288ac8b020c05056438b5616c4a7b564182ce1552b1fc41d07b958f62d585af1a9d58ee08281289887058c0eb4c4198863102b1cc31917fd58deb1b8de906063782b1bc305060e3952b1ac16301da075ab19ceaf0b0a3ac2b18c467015d58be11382211c9d512ea2581f29d87103c2058ec2a6d707649b5562dac5a062c0c08ddcac5b37a40be8e20ac5716ac2d783deac5303640708db8aa5b1de43bb87850f2654b26a7c46907bd35266a48d4e9d173a2c6d881891bd13a2e0c58e8aac4f006c03080aeac4b08f41a256239db616147705621810e032295cd2b904253a2e0c68da09ccf399c745821d1ced399e11582211ccd581620b9604ac3f37cc2c28df0ac3b390c0be8e268383070436085670e99586e3509410ac3337bc2818ddaac2f05f407f8446ac2b253477656138d263a22b08c15d0399582e0b1812cac130d440c887ad101535762f88cf89aaf355c2f88d5cac0304d49ca8538abfb041c0954cf38be233caafbc5f90bfe2aa2621c5f118852aee09380631fa125364a68abaabeb293c52983cf14b157be3c580bcabdb1e0c0e355e38f721e6c0994ded865628f26a6c41b2c1917ee2d585ad0482353431544458b5616c4af141c1888a17ec0e085ab0b5a337466f85f31dd911162fd81c10e2a0e1c1b886c70c8619242d585ad0bde18946f6862b0846107c354827f05b211b42228767072a33746078cdf1902328cb008bc69d2b3a6474a84491b5d11162d585ad19ba303c66f8c8119ce328c5e3866f073e11126f6d5f50c9657e411f828500ee01ec0e087150b5a16ac31285fb0c865834354846714ae33746078cc3025a37b465155eb865631429e3c5ad0b5610949e34d4b804202ba4e8ce1f1c320c1c6ee45fb83821c542d585ad13a2352c21085fb278f4f1c3154e3f8b6a38fa4a6c5ad129a17e452d55d7829204d24c4c16d068d17ee4e88d4b084226240e087150b5616c42aa8baf00ee05b40fc95f51c9a3bb432185ab0bf61a9413f8ea71bf23994afe8dc1060e062451a4e0980920114704555981be4b8a6a5c9d103821c546a5807900f6108c1a39336aa9f02bc762c0210251352e0e08d4b0a663b926a5c9d10382352caa78eed0c863b12aa7c077025a26244e8960b0c961b04afc8241047e1d346fc828514a6302c23380af2bae) (ReplayFast.packedGroup 6 0x48aac00c0ed25255ffe38a84fd0a560b948f357fd8b5a5fba35ec7390d795e8e99c97a30ac55efe25f97bf2ef95fee8a990af03324402bf8c6772fe15fe63348653289d5fde08f900eab471a0495246b5900e1ad235ec63d0d7a22649a786b5918e568a31ec63d0d695fd60b990beafe719a4b7957f18cea2f5abf7c68126415fb68fe91f309e240cabf5c08101a20292bf4c68129615f9e3459320afcb05e40bb92fcaa7b01d4a9e57e38d164a92bf0d1572fbf413c0c48f60afbb13b445c435382e60d4abdcd7b906dd5f6e1af864eaf47139c27497a30c9d5df625f977cafb31c3c9d257d79f9a427c0cf9138afab12fc218846cafa7106c1f053f7a7ee04d278bc18f1e2d5f461c3946aaf235cbc2129790af9b0704a585795883a0f8293cd2792e1122ae37785ce8d6f14cc36d97950bfe5f349d086b711561c62be7c03f007a173abe6c6db079e4facbca5413a646504a27bc4df09ed5f2e26485652f9310d423757c78a565f1692e97c3af6613cabe0c68107695efeb40849aaf7b5a2c059578188de5e04238524585e21b8492257bb8822216abdcc25107255ede37087372f13137cbc446bb8c7a1aec1a7524589be4912368c39306d50f4e2da83d28587095c1b7836b05f20bec3688645088210fc161804f00595ed61e79708af6717bc1e4926eaf631c2c2f3558f8856223a922c707248913ae38c84eb2b1d1f3602780510bd9081e10387cd0f415ebe37d82ed09d920e641c84b6af5b077410857ab8cce17e437b85d6af534df40e355ed810603640bf95ecaf4f00cc01b84f8af1316a4bc44d4b80e2352abd2c10b02555e8e12c825500595e862519708af3f13c48a8579d89e622164248884af37138c369525d8db64972babc6db2ead525e26f9496af3319acbc657978d1a10ec3275795879e563abc9c3dd08e5497637c925caf2301dc317578f8ca217fc34a578d89461a52434c66b0bfe19441e784a32b1e21a434a50df82fa437abc5d5fd204d35ce2958d72af131c0c44c47d985321f642eb57878d061c3c2f444f78a5613da276c6db09d95e1620e83d8851700f401c828aaf070094014817aaf03131c1ee577f883e0f62bbec43108dd478e8f184491e955dee38993a4aef3392c950577780ee01c417057758856114a796d00503063cb2896d0311e9e062489657738cc6223abb8c23d05c136660c7912c9b23222ca904d899b3236242f98d909b2b17fc6ca576f88be193aa6ec3ab29b95db686f912302fe3d2abb5d68b015d5da6b2f808905115d9e32885ff2b1e21a434b576581de02d2bb1c64508d55d863368696aebf1c2c2f4574bae925d2c1ec43bf877e0f62baec1992235172637686130b915d6e03a975980f20732babc6f90a561c72baad11b203e05f486c575384660842ba8c0f12ded5d3e07981ccae9b17e46c3533b81ee0ba2368c6d106ba158a161c2bb26760b0aaead5d50c5a49baba5d74900f6107c0fa85c8ae93173caea81f48bb321ec2ec54c7811202ca3e8c5ff0db219443e885e5058a2324a6382828ff3081418f82990fb61fe2ba3d405019a02441b65745886a4d02ba1c6590dbe16e2445c4352569201626588048fa319a432885e50bfe222a3b9c65b0b4e07b4122837f0ee61f4492a57418be641e29e1d3c3075d5cfe20c83f2a9ef1f74a5f41af8cee02ec0d792ec917f0a24a7b82868faf0e0412282c724be4f3c3eb88bea89f513c9765383899e4e0aac8c2ef06ea51da1b9c2ef06e656426a9c5ff1aa55cf619586fb0e3555f6310957c887316b421c54658ca65192b9ac6532e694e2e0a9938aad1b0ffcb4645098e0e14221e2c05107894b6602592d8901b1c04406451f8806147ab8dc4112e3551be370946eaaa30694aa8538d82064e32b79c6f52de5565633a9594ab67155cad946b58c721ad2a73c70729cd4b5603c92d4ae6f0bc4b9b55c98cd25722b3ec1512cf95a1e06b9686adf710fcb7d4d0984363422b31c0e92cc555760a7955c8f1b03443c6556f829a55baabcc2252af155161209544aa3f107ca8f4c1d86e630725edc38117b5503e37b940eae3b12349e5571184765c72b64c4192e2154be11d952eaa530904a945689883e5a22af7c2352d91563e328958e914f19c4453451b870e146a3d4c0d10f5130be11b8c2ea9db035ca7654af81c652ba44ac147112921b611e886c85a3035416895ef0fbd5a060439680ae77058c0934519808614622e2c4130b8958860729620ae731074b0654478826511a9edc41527b54b460ee92d0a59b104c96652bb807a4aea406c39b101a4b7ab9bc24707360d3aa32d4652b915cd6a2795c8ace7054cb39573385b252d2b98c6310c6e5452b97c4250aa94d9611e93648bd71a1c2f5572d846e07d228fc14d0776140c1ea851f0a755cae07880b4ae53105424283f8ae4f01ec03a82e10d020ba2b92c2210b6a07640f857238dda1722408c47701ae1e143c088110f160f9c00480c0856b096415a93e4ae4303ac24693f0ae3f1a3424d550f883e543ab8ec5c303f15c6e116971982b21de2b8bc0ef2ded5c569bb96f0ae2703c42339520a507007c1ee4a038336280a3f2c7e50f7d025e11f9282812b025c04a864eae23176c24383f4adc303c4b70553183ba54c2b87c48d01d61352958c67f25615c36b3f970b81d23c9ab84c42b08955c1e9798698ae0b)) (q (ReplayFast.packedGroup 6 0x4d5c0e188c524b207c436d8a5330262e3a0f8c1c3118a49640ff8a1d03e22e120ffcc1d2e6d070e190820903861b543a741c38c720c8410481c31a72159c3a841c38c720bc437d839b118e1fdc22788450e764c0429985ef0e3a0cbc196832b145e24c451c8c110b4e2ea42f9860511321aec60a8c1309c2137cbbd94c503fe30241919473038606ec9fb4a3986420824943463984be294c60581f1918e21143fb839b0df60bc419581f086430c8431c837706fa28ba190c8c524b228e446388450fee0e6c37d82f11832298419586dd03e35cf4190831f044207c2c1fc3bd07b52d5e3408b56b06319fc24d57b389561a62bb9c6690d29580633a97728fc31f8416752a58b5a1a1c9524a6d8cbe196453647e58fca07123f1c67f0fc51af60a69600889f011c022832286171a54bd9844e83e3231c422871d118a49643f783752b22545418586bd061a07c428087a31129563e32f958eab5f1b74b9e520d8942483236cc6d92b5d341e25584af1a0d51ce33a9584a81f603494841f183b207c29c2c24d0d020b6415d52df8d020af231cc6fb0c711f3ea3981248c731b5ca27420987361d5438a83490c720cac19f83b123b907c63e787c70412503c0f846398c72302a457c8af2e6d30962b38cc2915f4d3c46693568c7318e41b886db307e60c460c46b5ad1622ba31cc37105e21bec31c98312a2a611cc218baa8c731ad41b8839b0df618e417e85333062309460a8c09119612ac9c246b58db60dc41cd86fb05e24b7c17e85332a2a1ad4c1888450e322eac2f78681308e0704bf482d908761a9c604849d0cea136497652df86e218e235dc6db0df60bc439d984a8c7315bc36d839b0df60bc439d863925be1aec31d92ed118e612e3f7889909be612231cc6db07361bec178873b100e4d3c3f788cd0c72612652a97311819611e1a48388984b17949768675184960fe37d944e8c73137c44c863925d960d633a92ecae631b6c178983ea89f0bc41cd97310e82611ca275833849a0af2c12c6450d4909c6138864eb023061c79a57ff89921aaabe3c5a90fd241e2bcec5a7079e5e7251cc39b30260dcc51c4d7d874e35f2706c0bb1fad34e617e8c5091471b6cbe3483d8ad21d4217ece0d11460bf41d58bc7163a1c5452b81d1107a0d642bf8c0f067e32d419580bb224a3f14870817f2a323d3241ec71503a2295c41e82e519a26094295884f23fa454c421818b09ed20f62be82fd99ce1ce437d88a3072a1c5417e8371181e0cfc19582ed1d4a5ffc2768cd1118e15ecc0892ec85fb339c451839505fa33446be8b1c85fb20f49438cdd19ce1bec45183951a723384c1a82fd181d533619594ccb04b609458e4e2984a20b8241ece29107a339ac12d4e719a120f658e857d19a220f4a734e2999ca1bec45183950db638a465193e7117222cc428924d25da19d465a8b1d29ce5ff62bd8cd09c53383437d88a3072a1b6c21a8a5728ca338471488c70fde60dc6074e29b0664c4c5e397fd19bd34e67068a571316261c45186db076a095c3408e291946303c69c8cdd0b561decba2c5590c9d34e669c9289172538a6ba292689c1b295cc248c8111460e5458e857d02e63834403982489d7211436d85a709d5383658e82f10e761bec36d871505ca334426f852b0262226470693191c5161261d888a2a89f5cc4a275847916618ec93a92dea68315849a058378db660dac22c2490a7d610e21d98418d1a5f32275c4eb1131528e2d694a2b06b4bb42bd98348bcf19ec38986110bcd60fe195811f06ea0c32c1ec10f028514fe29f834eb01b19ecc064d7da9ce21446be57358cd25cd2c1dc7ef061513de36d84f6b073194c39f54898b4e5224a31583786560bb41c194f287df0fbc1e358358cd219d469f5833874a53d2be2c52b0db65f12a51c4e3294560c6195839b05e21bd439d86b50c7a5ebac09c3792e6d2ea6c0985e485eb0bd45d4582f804e05eaa28c42b0d2a514423c45d98bb2214ac16d3e70fba4fa2c15d6a1050949161be9244a8170ae411a940ab0535464b90846ea8cb19a4a3244eb8db617fc27558278e76091cbb9c42b2ee5500636d9400b04b56446075823846a0852bd5c2052f55228e58e8c511146339c38a83a7181e0cfc19591dc914715f46688b1d09be3144284883d907a228c62897570656303ac10c6f526554bee33492fab03f1974320581d8b5a189477647d38ca20b1ca6187d3279d606e0b990e6af8f137cbe356bb81125aeabe2c77f1082228cbe25819823e0bbcc0bc1ed298621c4188541f8cea507a826c17d209954561cf867704925452c0ac09502f5507e0b983a1283e4bb217ec5ff0ca21bd436d88c9118e604c9d088450b720bf438d58138bfe169c37a87390db6232446393a1108a13ac44c58118cea32d2c07d27510d5603630886a4b01714ac90945378db614dc198871cb01319d43ab58078be6530ac02c5ff1aed173611485ccacc70df43a155a186f64ffaac3c2ef2912561a447c651111d54ee1189662a05f039c0634d7d918e219a691d1fd24061c5c8ea4c37ae565d943544aa780ea0f6217acd231afa2a9c9448c3685e705f481741efa22242140cf8fb480230bd417980110f8207ba69cc65b079e1a0416c97cd049a10a4a9d828703d2026cad08d3896c356641f0841b0d452cc659883cf16c1600e827924109e2) (q (ReplayFast.packedGroup 6 0x61eea189399268d607e1cd95c8a75f194c3a0434f8b4e1cec123981e85330e5c1a78205275e0a62c3cc23b03ed61de17c825b06dd61d6b4580ac9e8b3d140bf911eb0e742640cf8fc89f7f3efc0cf908ca5cb19c497258718dfe570ac37c6e9023e0c42a82c12b2bfa5412a19c65f286561b6044802cb0930bf457c54e58376539245bc671116d5d062d3984894731bec2f98a392e811e7e2ff85f319e118167e29093033e44922dbc0470f3d0f361e686050b6d09be335826eb0d70f24c33586988320fd22c4c1bb0b1150a632d9429254d132e2b2843530ca11c426596f6b0cf1324c32c4350aca11aac31c2752bb16166c2c92a6b0c30df4531585f8d461a9407b84d4861f0c3c62d5455837651525d9c3a71765615e1cf9856b0bb0e7c573585b8a565d0e1e79431289251ba199d743066561669cc9430b0af0e946225855874a5192bc6d24d262d09be2ff978c84db09bc06d826cae87181c1129742b0a714cc69c5847b08e4cf2c28c3a9074a2802c27c57b162d202612488089a371bd4c108d1b0db1541e37f8a9caa031f743ae5429ab3a50a28d9c5292a01465e2b78cd69f8f46cc7e38293232d18fe2c9856284c718fc131463b8eba1d6c31d9506b0930f3c32d9848b09b18ac35544f389be13cac25c8c9297513ce29484f290131ce433a842b1011612625092788bb317642864b778be22dda258c4b108aa036c34c581d8ca20f3cc0e9430b08f23143b59462b0871c0462b583b8cd21d72c1ac8b529c949c6255957f116a49c2c15c6032b4d607697c97a0b0274a9c9cc8740b00f03fc962c14f2589513e380944ea773194cabf4f1d8cee09241cf837d1e3a4ee2becd6c50d555f16a0e9430af871a2c3b357af8aca49aaa85c7dd2971358637a950b3041356e6aa8d610be6356a6abcd531aad36362fc85f11b195eae03c80770c521cca2e3c6ed0b8d581e30d86aa84c7098c229543f894210aca1f45c78cfa1c242e3460dac0e183226cc4af09b15e3e0d18fdc90c31b8429986f510c15e2e20b83f6aef71c343985353a71e08a4115871a8b8f186cb5193d10b8e1a8c9a9872c84d309a47b056ab88465aaababc4ab0ca6161c45a873eae7b1bd43ab573785da1ba444b536b8fba50c214ec23103c60a7410747cb906a11f23cfc21b26d5002e3cf87cb0015569604080bcaa3b09fcb8b531f84f6576a8dfc4432d6922b60a0813b0e1a55d2452c6eb0e9921c68e4902109e246fa3f8d14122a613c480747cf82a603fc3e741258f2e04923f6c02500465d2a3a1c431097e11aa187d5450df6322c3a18d03199e1fc4a8e8c1b05da0c3c41e8cae861f298c36d811f08861fb436286ef263e33bc9448b9d04a2597c0f4830f10e24d1a3f6c7530fda159c2998ce68fdb1b6c38e88a510861fb427d830f07920f3c0f485cf19dd1fce38997a48fe30dc4667954519161d0c6818c1b0db6298ca8e82ed29e61fcc42487f11056047c1c38b9d115a32bc27b8cdb0af632fc99995a4915b0dc466787431a06306c36d8a632a3a0bb4a7987f5115a15a4b9b926b09c65d5c66d57378e86340c2b48ccf1836298ca8e811f0e2a0cfcbc554c180425302b98c20519ed362e1bf8d8a8e871d0c5315663b07622e2ae0c4bf0cfe1a8aa38c25728e156962b78ce68edb1db46674ea5ae864e64a3147438dae1cdc38a833f2a3a306c1c18ea50e8622e4bd78cce8fcf1f9c167554583860bf466755098d02093416c982b0579538e32e9806a98716acc0e53b98dc2598a1e9c40b07a536660c48d989023100440853798dfe60d29a3c6e529c54a9e37292a6a2f71974a614ee9884a551217fc6dd05fd3b8e039862e9b171974a6181ed277130760a7964c97d317cc6c54ae997d22fdc1f28bdc8fd7196ca144719869e4de4bd5450987322ba2270c42109a90d26264846f08e64db421996c52b810cbe26486a8865b01e49a342fd865e0bf42998349065a137c6068c1d14a9113e05d8fda865b0d2436d86fb0e2a0bc4196832f05fa0b94299844f1dc61b6c39d88991172598c517432f8ae65422196c32d06921c5419782fd05ca14cc771432f8b4e0cbc2958ee30b1e3ba2197ccd928e6334a196d5090db61bec178873b112e2294270871d06561fac1968c192b4a3042196c7eb0e761bec17886db112e2294a84877f09c21c642f7871d0656210427983490e2a16cc19685f30b6a5cc417e82e50a1245ec1978c1325965f62b98c6db2f3a17bc60a8c070cfa5702284c73b0df60bc436d8897109e142459347eb85e21b6c39d86fb0efe1fac1a4984889c314cc2b98d38865f1b6c37d82f10e76225c45284e10dde14cc36d8897065d569637797c4aa3b0cac60d550983860d2466d852b14c6307460d48a39036211445154738ace50b21a4c57d069150a61e793568c2318442e553f7917620ac9ab53bd80e2135293cc42b24f14d5e2509708a68f01c426b434983860d245318b2907620e642b782fd03a206ec89d5301a68e0d3a945c2f1073251da60ec6db0df60cacb9895a50e392eae33584ab0d292ea63338694909b518c4269740947350a498046bb879217bc9fa463986562eaa270c6fb0e3a0cac60a86d91821113e37d832b06ee4a2c38e434f85e24ef2197c77f114a2104be19300865b169ca8486d8864303f4a8e4209a4b207fe124834e83e319ac255978e8387) (ReplayFast.packedGroup 6 0x16bc04781070059395e73e89f70006190c32585ad1cae4a44afc82bb071a0d64af08e2e9caf27dc00182db1cae2744af9c359071957862f7950985b61b1c360872d1abd3aa632186a5065e57e416895089cfb25ac5e84e6d82d6167496449f7838216ac001837105b61b1c60d82ed19de357c5ce86e70cba4cd42f798a3302d0b462d685b102b708d4109400392d6586c73680031d51021660d98c719dd000e60d82db1d1e16b42d8832702b639ac10982170566000c9488077046a373473e96531d6a58ec7038085024e3882042c085034a62f4168415b85b63a3c2d585b10632381c4fb813b00ee056c0fc963693ef0b6c74785ab0b5a16c42d781052c6e57e40fc8eb500f6174c4fb8eac9cdb39b40e08c1b173a0dfc5314e6d9836340c1c18a629bf7386c6fd83191c3d27beaf98e3492d716b42d8828d042e25ac1da8e6c85b70b6caf089ee97d32fa477655e18d8e1b04b9c960d0e564c8a6c9c5ab0b89363eaf08e4097d3363c2d585ad19f22fa46c9549ba93610442078ed6a937526c770561b8b5a33daafdc5ab0b5e57eaaf0ce350ba639229a1c44307bd4cee99d8eeca2f701e4b0647b58cb21b7c3da946293df45ec4f78165067945ee32182db22f608f43524e818b5a16c4af04d598b5a16bc4fbc3f70af60fd24f7c9f71d0245ec16d86430b5616b42d886a30d4a554c11e80f73172084c6ac816d13de634467b85d31d8226acb744d5985b63a049f18d589d833b042da8e5a9ab31b1c360872b1ab127de740917b05b61b1c32186c113ee4d0a6f0ce5f09e237826dacdb51b7613c46d053438d4a1cacb12816527c635662d585ad319e35624fbc16d1d0245ec16d86430b5a16c42d786c10d461a943a79553047a03dcb1282132d365a6402f802d2dd227dc99dce790ba63b528bdce81317a33f2740c2db1dd939be11e933a9bc73bb476585b51cc9357e1878d0085b7090416d8fad0679319e64598611a052f96372981293bf3a04743492d9bf2585c71842db8bf61ca4496961b05b61b1c32186490d9a16b4026804b00a227dc24d852513824d0c4ef42db8b5a16c412082131cf22f9416d85ab0bf61ca42d796c527c6333a16dc92d0bf6188412092bf05b62f425f2c5ad12d75cc462d492d8bf618848bd87290b5a16c412082130c8616ac2d786a9065e4d2426883db30d263ac49692bf12d62f946af820518cd357e2d585af0bf618848bd8643065e0f6c12086a909a216b42d882130e524d24c3498eb125a4afc9f18d5e97cb16ac2d785fb0c4245ec321832f07b6090435484d10b5a16c41098729269261a4c75892d257e2f924b5ce751cde378c2788cce925b16b4026896b13ee24b4559820513be39d470085031ce163ae8bd8643065e090435484d10c9616b42d8821305760af49a495f92a1263ac1d8864b0d9e4fc41b658eb8d820e4c2c8874ca2f745ec673561b8b5616b4211961aa2f745ec32586430b5a16c4120821331d663b435082bd01d617ec310872931de2acc2468580b1df057cb4d9416b1db63ac2fd87292bfe5444c6d58eb8b5a16acc74d5532821603e645839718b54e5e12086c70b5616b43609411272e636a8bdc5af0b565b142fd87290b5a16c41208213067a059473c980f22f62f969f18be4b01f17ec39485af0b565b14633d3e318cd45ee2d6973086e745ecc078372b1cf5a6494a58e5884a637a4bcc97931c706240bf8ddcb1c30904c5258df847e61f2c5bc5ab0b6262da72cce5d1b52112472c58dd83762ca2c6dc6430d513aae6d88eab08923abac09c65930254f8e9f18df8b1b30a4c71a58d7846a08424bcc9791bbd3a46036806905c1394611282291ca1395e72b8e91060e37aac6ac6c70d821cbac69c46507b5634672785b51cdd633e6af85f31acd63360dd8a629c7f38fc7195633ac6638eac65c57b0a995276325828505b20b74440529f84764a7c212949cb1930c1c72f4e819bca13c47405613ac263b9ac63c1ed173963167328e8d04ce3702c61ce651d4e0c1c6fc58c18b5616b4c5fc07500e618a2c34c5ad0b5e61a26c7c5ad1b1d62f62d585ad19de17c467b574d8d8e16b4360872d1dda363e6c785ff0be2365a6c7c5ab0b5a5d346c758bb8d263a32c5cc5ab0b6209ecc5bc23703ed3b1e73085b51d8d62d623783deaabb0014aae58b38e5e1094994565b821a596ac58c6c70b5616b43608625046a62be39798ad884a18a2c55c5ad0b5e11d405d83e507f6373ac54d697314f108426d47d3848a1f4ac52c42330f9628e5318ccf023e306ac50c6470d49627e06c814f031207129b3c42126cd62768848f3504ce4472c4dcd3919c55ee68ab92410b0a48f21b4d7b906d145163939144b1330e041c288dab12f614c38e5895913a21e445358938c42188c03e5891a2ae06240bf904f024e440a983c67f00a2012c2189306ab2b10acaca588f9eb643fc0c19048ae7b19d4b9e588d833e451c23b914cb11711dc7c258898c2a5ec294fc03d253d08ce119820e92ff59fc79341af875206ba4bec97d12fe01f2b74c0512dd148360d9920c8f6706cc8ab41ad8f6606b2c43c15f29a162168f8903109e247ea14cc6730531620e19f91dcb10356ac459434f905a0d3ac3fc41507ed14fe17786e30a7d4b9637f92ec911f1c0c97244558b4e223a226c4550c6a1132c3ec5ad0b5618aabc6d78d1165))))) (q (q (q (ReplayFast.packedGroup 6 0x389c0c480a32de200046e885032cb6382a6ebc17f2d5d2a6601a80311531374e7408e709b2705f46e94a8d819e30fcb1480872d7d23ee76585ab0b8a618476582d52bf63b6c070962302ae526c2d585af1da6012447d8dbf0062364c3bb805d26ee20fcb0683df00ea110c05196f1096e01fc6eb8475018d23ee765963d05a907de76582d50b5616bc0fb88fb151a353c6df4dd381fe5932546cecb05aa07dc47d86c70d821cc4c3095fb0b5616bc1ef84691b7636e46d787170b0a159467141f78c9616ac2d685b104322a34115822d044e088473d8e531cd207dcc5c92b8951b08642d685b11d46087c1098e7691f72a34c308e5b1d960b54afd949b11f6364cc3080d900623b2c2d585c51ba63b4a6c9d8611d9606240bf8df7302638ba47dd8611d9623ec6c9818902fe379cc098e1e9b273b2c16a95fb11f62a34c3080d90062396ca4d8d931d2e374e024938691f72a34c3080d900621b1c36087311cb63b2c16a85ab0b5e23ec76f8df32c1a0f7c2e2807908863b3c093953f1c561e140bf8dd29dbf3b2c38b8ce30b5616bc2b283de9da337c40938e2691f72a34c3080d900621b1c36087311cb63b2c16a95fb293606246c98ed10e2e23ec9c34ed19dbe3b3a546d8611cb63b2c16a95fb293616acb118a8d2c3e3b4474e8edf0b8a3b3a76fc22d30c2062406c80311d960124a9f878500621ddc3c985ab0b6216bcb0683df00f6110c0519253000a097c09081f731913b46c308ecb05aa57ecb118a8d2c3e396c2c28e99045a35362ad8d4c9c23364c7654d4db0c2062476582d52bf60364b2c98c7010600c42d585af2a7e1e149a180a2951b618406c80311cb63b2c16a95fb0b5616bcb0683df0b8a01e422181272cb2020c0bf80a30f0a2a34a9f8ecf0b0a3b32546ca8d045a595216acecb1a9a0b52266c4cd3181374e05196f10106374caf08e2a953336a42228dae85ab3b2c2d585af05aa1924c5a4a8d845a089c74c84451cb90b56c308ecb30fe0b540708ed885ab605c16a8ee694072a1c54683e514f10b56b0985ab1d961b34c7985c530c2593cc3f981729360b543638edf1bea3b440198049140638b4a84852531662a62501c5ab1d961714768987f2c2661848bd82d51c225ae4c308ecb30fe0b54c0b949b31e6593cb1584432c263b642d585c51da24dfc0248df500663b7c32185b11532567c29e85750e2a54644a68dd50d4e30bc501537f90aa4dfc3c595672d0e375254cc5ab0b5a2a64c7a8a969c233844c59938cac273b2cc7985ab0b8a605cc3f98612c265946716817d1be9584e36686c72a121494b289612b1eb17dc2f9885aac273b643218df503163acca8e86a72c263352c79d17b025963c671681811d6563b6043968105b20312b1dc04d2c7545ee8bd8ecaad0f066cb4358eb8092100c9c357a981be03646d6565d82ae05247074e718092011c7385651b1663b4272dc1571883055474e4a038086618476585ad0336280c0e3828d0f721efc3c594cf08ea4b34440932d006a3974b438e5a9103086444093ac9407066cbd48a02987f0384b284c299a7230a261ccee12cba3b4a16dc5ad1872310416d85ff187d605ec0b8ecab1a7040c35e58bbb1763bb2620c5ad188230e2c67c6430b5616b431298df0d51632e35196148643051c19048ddaca62372c63c5ab0b8a3b32c5ec5ab0b5a62f2b8cc4032e3162f63509328b1673b7c2818e1089f3137c27c58a381da628ac58ceed31763b72c51c597267d49b69368894b0ff16ac2d7841b31a561b60ae94d0aa1301340869508b0d31654ac658619d963934b06807500f259e477558178b5616bcb625813820e5834ba6c07902515cc636386cd009a014429256e9850a0e4ab66c4670ad95a6e2109640ac77041497e4ec59d8a4a5251dc34d063a28eab1bc1632cf15896233972aac37058c9d555e180965782b08c5ad0b5e61faacfc53930a614f2a84c5b10b5e00e4c3642a584620a9444053a781ea5842754c65b2b3d398e04080a09c9f0aa4a104dc582d250326aec0ed25412fa628b814093ef021c056496b87362ee23f2c15501be1f9416747b181a6037c6e54367846a6292194c6c70d8262c439642db8be63572042c7b10332066c6e240038652000c1ca82db17a2021462d86430c961b3c15d8b290732322c5f4836685b7316c00183a316510b4634b92f3275d02162d881c10b56000c0fd86c118b60b6c3638d5f010a1cb42f78e531cc60c4c1688e4e83631b1c360872d0e5e059cc49400398b625ac5e881b113ee000c5f4d3a705b616ac2d68e7d0c4a2fa273ec6c70b5616b436098b30e59395e2d685b10462084a4f7c9ef1c7106c60d88c1a9bf7039cb6647b19bfa06946e441b18c96190c73e81b1057a0ca61689508836316ac67789f7000639f46fd8393056602dc37383291cae07444fb800306e20b6c5948d0314c6339c32c81bb0e8238e471a88b306321ec40d84e579d5233f2194c9f700060ca41c9869102e20b6c36386cd0c9616ac2d686c12e9a57e47d68625050a1cbcb509519084a5ebcc654dfb865205c44fb80030c961b3c1b7838c8653192c3218e7d27aa27dc00182db0b5616b42d88e5724fa37ec15e821305a201cc03b8219024e387c6e38e1d1c5e0ca40218393039a62f467b8cef04be385c2fa89a92ab137eeaf08e23056637eaaf0c03b0b62) (ReplayFast.packedGroup 6 0x4862ff86690cb21bd499588c92de635849d095ac80af196cae5405380ae014c2cc812080a7014c39880010792192423596a11db2035c6ea473180ae164c090c1d100ad02762c9929280a7048406d80530f621f141a696110e623a0c70180db1d0e140c02a8e37019e310c06d80d11b96033c00083c91bca277c5438183013a387440f847527e11cc63e287b1069a58440298055019e00041e485ab0b5a37743988e57252637f47228e491b1e39042818d6b088a38fa398c7c51bba1ec41a6961100a6015472b87a50f821b1c36087310f9238e23e0ce571bba0d34b0896432c361f023e4c5ad1c8a39246c7871718e91e9672b89ef0f4a4b221a6c6c70d9a0d3429247a59cae377403c81631566590cb0887c10f9200042d58e0f1c26376c6ff8e050f4a555a3e4c6c10d8e1cc43e489f7147639dc18c8ea2947716ac6a487a502622d324fbc0010b56378427898531bee58642da8d6c8f933a7418c8e748f83000436086c70e6216ac2d689f71bc21f24a3d87c11dc127de2d585ad18c2318c5ff8def2be11f2600084f130a6586463547c58f62014c09080db01a2037402a80cf0002390c7058dd11d0a3b5c1528e7325263a6418c81d502c637c4b2184f11cba0c1c5ff47c18b6a31ca3d8c0cf00a64cfc02b47a580020f242da98d116c60c646ff405780aa3932029c12100a6165406e8edc80a7048406e86c70d9a014c29285751bce3b72029c12100aa1e943d880570f82014c2cc8dfc8f831664722405780020f2432484710b3e3932029c58301b6034402a805300ae00042d585ad0b32372471b8e411bba0a941dd85031b1e0fa468c8d6b103a0f3c42a85388f63048406e80551c86164c76c47a58242034406e85ad0b5e58441fd84971ba1048609080550f8a369a1a6c415156504860908db70b5a16bc3d29611069a0fea3d2c1211b6e581402a8da70b5a16bc98e83f515660d3624b8db901ae3672090c12100aa369c3d28d9d0f6236e40718dad054a36ac3e0834d0f8b164c6de47c19b42368c00083c902d205acb218daf1b6a36a41839638869b01541a68da68f6301546d3859903a11e960908da300aa369c06780d701aa36e46d685990f4a075c6ee8dbf1b421b1c360807902d205ac55996431b5e1cc46dd8c311b511e9606b8db901aa36b402a8da70b32140cae68dba869b033c0ea412180aa369c06796371b79015602b800101b2034c3d880552c5236746ee82a51b7e36ac6f98db70776174c0908da32e4236940818199069a1f041f487a52bad1f066f98db709fa140c6dd85950842059c2a6434d80aa03640908da300ae58a40698d9d0f620a946d58ddd1b7e37cc6db85d32e4236940cc834d00020eec02580cf0b5a36843e085031b7610849b296431b5e36a4183831918011f06b6788948243036402a87b12c5237746df80d31b3a0a946d58df31b6e174c1a6804b2cb604821a6c0010b5616b401e87c513cd048602a80d90f62034c6ce82a51b5658a46ee8dbf1be636dc2e9864b0d9e16b46d287c11b620db4641834d02411f162da8da88f83015406c87b101a636741528dab2c5237746df8df31b6e174c00085ab0b5a62e46d485b519d104866d982a92e3901563d880e1019e192c36785ab0b6200e46178dd9187e27dc72e804b010e0a947578e7300aa1f04713836d024258ec5468df11d720c241a6819d15d91f062d885ab185e39747e88df11a12097cb8b412181c2376470587b1187e0a9473989f71d5e033c32586cf1c4e0db40c0812114763ae2090c087151901560708dd90b621ec42d58c2f1cba30fc1528e7303b2012c01c808725fa03ec4fb8053019e1f043e287970242382c02a8a8d1d71048675780392a1258ecb168df10612048202ac055019e0c743e44dd981a626446ec4e11890a379a6f9c4891bcd37be00083c91d82174cc684de78b5a16bcb804ddd884662f26e3c3bb07cd081e10381328f63037cbd487b101c226447424dc3a6ee1e4caae80a29a9f036442c94e11bad2fa60b08be89a9b10049964a99880a4cb2546c2a90189000676597391d9616ac2d796c5000123ee2d585b11cce30bc9d641f781d2393a000c00103ee111474093ac85ab05fc9c6400183ee3b2c16a95fb293661842d585af00023b5c47d8d4f02ca36ec0938e2b2d2a49f470748fb8002384476788fb30c23b2c16a95fb1dae038477085ab0b5e593c6f980332a7e1ef41ef84691bce36ea47dcecb05aa57ecc3081b52bfd000676582d52bf6618454680011d9623ec2d585af15320f7c76582d52bf661842c2815708d235346dc4a99b0c200042c281f71d960b54afd949b1c22374c0ab83250b5616bcb0f8d4f02ca0f7c7688a991b72110c3bb93771bad000676585ab0b5e4d0c76582d52bf6618454682d51d9657eca4d81f711f638440008dd330c2055c1928e1f1cb62a646e0877700ba4ddc41f8dd71b8637bc9548e249b8757ec6e1844502ca5834768812700ea01ec25d84771c32371c34886931c3a0ba415282e704be386c14695549b8711d46f88ddd097611dc3498dc327e6379272dd63d1d95387e16a8ecb2bf6526c0fb8e111ba661840ab85ab0b5e00cc3bc87bd1bce353c6e04de7b0c206240e540019ba661840ab83251d9657ec01f85ab0b5e58341ef806700f211a4b148a990eee01749bb883f096e3b346dc8dd71da2)) (q (ReplayFast.packedGroup 6 0x26544b6871912a900664b78cf912ce0bf44e74015870e004c4f780151342263c4ca88e11266255449186dd0be60bb41958d8a802b01b41368017041e0e1c748806b002616e401c89ef00d200ec00c806f0b5a1a0c3879359286a17a41ab862f0d52193ca8d88371342261c47089330cba25f2009c3710b7227bc03686eb0e121d64a69801323120d142f7826d1252263c49989230fa6266a009c759007201ac03481d704da1bac2dc94d31d221c244f7801500da01bc406835706b2462419e813b0c5219f400988a50d5220dc3274013802609b403480c5007600f44848933010a2742406c06d0b721c2437589ef00de0e2caf447598b721c2437589ef04da01b40379189075a0e2cb7f465d823e14cc82545b9802226aa216c24503da0dfc92a42438ace229201cc0110ae626aa008c663002210b44cd803912460b1c4f7898f04da01a403682e7007a16e449940398cc60044216826d00d201b41738677007200f41459303050a0dc44b68243101a2552008c65d134a24cc4f7898f124a004238dc303068618ea181c03b007a0c0c18290148c7700ec01e916d061240a22ebc2ef2a2916e60f69164802300442dc871b124516e633185b91266268417786f52a2a0dd447045b9802219744d2847f8dd61d3a008c65d00222692216c65d134900464918011085910be08f900c885b0e1c1b8896d1266198c17795150dea2682017c30720410046491838712da01bc49186eb114a11fc4f78371007200f449d8285314217bc4378663073e19dc124875910d6005c036826d0422253c00886fd0c7626dc95389ca8023198c1cf86770492545c3ac886b005e53d4a8a88c90d660bbc43d893711a2250c4a3842f085a16e42eb8201002124ee3318249073e01bc37588a508fe07044f783710cee00e401f8273127619fcbea864f129e10a4a8b493b8cc609241cf89ef0cee21bc4a7951712a254541778937085624ea4a8c6fd1329253e00b806d04da0844331894f05de545437e863b0cb626da4a7c9370cb6250a23fc67b0c2a4b5c38583af31125714139872b257a166c23f845930bd24fe01e803f0b95197632e86d50dc21b7cbe789c68cbb198c4aa98550cb924be2f792f491cf09b40348039007a01b412882e70509234e08f84f6917f60e4356932a8e3b12bc91e471bac8e09444b646d98cf6622232ec9fb12aa266c136865d1251184601e803f0c21198e13689288cbb24cc98b87010cc619744d046638e7a017a32ec8c50ed650c446388450fde1b8401f832b306e1c74c29986711cd18ee01f93a3075e279a2e6c2ed186114de99584ed8fba60e2186c3cf061913ae93a924d074218ea1e6c6e50cba60621a2c70b0c2a4622136c26d007a00fc4998345079a2bb44c743cd924a248a1a2c93304da260c01c8017007a09349da899b079a263c1a28973117e0a141b882c509d621bc4d244eb8ca219a401c803f20ee22ec43f8699093a10d423643cd807a00fc576434593f600ec01f83cf11c2047c820430da4be4e6492842cd8cc64cc2136c34513421b5c4b4830d04da257449f925f070207b419582ed2cc509b6186834512d219844c189a10dae1bd4146802f09da234c2e6895106f6091cad088bb117222cc9d087d5108a49341e6826d0a6e255c27589670cd217fc36c871b25ea05641664537a742169c39c985b30b25004b00895f0bde2594a62895889d700e401f97d52e7a2562136c3cd108a091c37a873905de07b49e7853709d609b49a945cd89da0c344b483451342095c497925f03da22ecc3d93a112ae538c4b285ad0d0e4a8a276c3451342260c37a830d0b4e1ce44b4893324be0e0419582ed2fb90c364b48983068a268436b86f50e7201ac01f806d13a622e4422834309da271c4b1894306560e04186871c89db00f401f85cd0b950c363f7832b05da13b418684f11d2517364e988b9108a0d144d086d713061bd42f7871b129e24ca166c2cd0b99274e1a289a10dae25a4330874100d601a4036806f313125a649193b5133609344c1834513421b5c01c803d007e19a432982852c8e0b141b893af117621fc34b85ef0bfe172c4c74345934a0d144378972924b07b40358069007600f4036806f12fa238408f901490df00e401f886e91fb4934b9e486f886a15a4238434591fa27bc4c789a113f60f3c036806b068a01a44b4895510de097c1748925065624ca492c039007a00fc8b48f4704ce46b2437c983079e00e401e82fd124a19a4bb38923058a21ba492c96f13be24924b4d3b5124627ec1e7806d00d60d14499803d007e07b48b4894f8656255247ec9d312d201b40358343129e00ec47e9028987f07b475243418682498cb9e4c318b4e4e02600c6530e892ffe85f8fa320d5260e4d5806b00d201b4037898312f92d3632992709307238403580690ae6073c01d8039007e01bc2be854d130624244c38529037644f48a8900b0ab62d348614b63a27e5e7c8064b4d830613c47984aed8dda173a559cf03200605fc7f94a8d82aa409251dc3e525b927ee035806900da01bc4be49df870e277a4b4c969129e0cac4fd49f7af8a49724f7c6ef2f9d277e126964690735bc423b88388f930eec02e88252a560f9a007c5b5001e0f4a209c413307d1e66abc87992cf91f1696994b3041d1f065e887b187422ee23d2c1990292578a398d37b0389) (q (ReplayFast.packedGroup 6 0x23e637f944091cf10c4bdf48e5ac1a558a470c7372b1d236e39c960091b31ba4a7948d7806e5a32467c6552f411ff60088425047e4dd20e4c22903910f061e096c48ed309f4b8b46b381c23532356cb2716160dec56340bf817e0e141c18b84894f5e349f343db8dd2540a0e7c0112fca4ce2020c04b00a2010421d849b0cfe26744c581cf008226b41ed890d0876007c03386b3267a2314465876b0ede60e4253846b0d5a277447f94e513a9129e4d683db121a1acc99e88cb0ede129c4d988e929ca26c2359c04100a2012c21d849b0d0a265a356c8cf0dde0f720e7c041135a0144025890d0876126c34286d50d5a073c4f1932b118a232c3b5876f0d6627d446784a713711ace9dc89cc839f1acc02089ad07b60144025890d08765c7c0e789d712561da41d488c70fee1ff44b041cf8d5a26b41ed890d2656232c3b781cf11ae129c4d948d78d5a26b499588c50ed61b541ed88cf13ba4ee44e141cf8d5a26b499588cb0ede24340e78975094f12bc25341cf8d5a26b499588cb0ede231c36a890d119e1acc0318061039e235c028804d0376451c83985030b15235e47897b711fd233e0208051009610ec23789ad121a5c7c0318061003a006c3a788e1070e073c0bd83b3124a248c47245e78dd61d4a1edc57b008108068598fdd033e455a0ead0b3034a3f720dec19b1f09046e0cc90b2808301044e0891f023601044e0891f009623640ea8fdc808301044c5801f00ce08040de8917119e243c1ed84a112260f3c91141bd808206f410088d70bce2366028804b009a622c85345e78bce262c100806300c2012c0e788e9037607547d448d782360802467c4350082007c0338be68bcf262c10084a1023512b635f86c30a49046e025804d02350806020898b003e019c0de83db0401129e025804d21563f5c0cf858c840326bc488806300c2073c475962703763ccc8a68449227d06f600f8067086a2f9a020c9090082244449e81bd118a1dac4de88eb070652e20ded4bf12b5010646b88e713162424025804d0b02010408dd0ab03aa3f5a020c4e30b56018c030805100ca019c25580411272252c93585e7128205c44a486e10dfa4cf4462876b293e2484ad188db124e06ec0d740418956014402089bb0bce26e499e88c50ed65244474404189c6018c030801d00365f249358129013605c408d80412529046e1c181bb28ba5242020c4e324d605c425384ab095a13f42d58051009e0104025804d119e23c447c85e72b4623dc46c86fd017606bc7c28fb11ee206f4100820502364fe246bc98b1212018c028801d120604a44898581123a12ac48d85e712324cf4462876b2922235a48ec903208e047c46b48e793162424025804d094242ac7eb858103aa240c371944527ce149c45988e7249a5cf448e41d580c6018402881d5311924961d383a112a5248e025804d03762ffa473c051009a239a484d42d134d239e27184a58e1a149205cc42b094a02e423d48e180c2006c94a48d1ab82458425f84310cfe16bc2d680012d860f2424d97d52ba663b243cd54516491e66948861516ae576a0ecc1d90f3121be24c84930c9d2036406985319c614a45ad480d96962d242978b508faf057c09d81410a4655d23acc0011b66112475c471ba5361264b8546178c2e3caa38cd3cd0196031c26d80910d02193a1f3c0112d550b4620282d0817f2f6c51740098f22208405f800907cd0f561dd83ff07a91bde203803701c205543bb46b1806203443ba466380ea01cc31645d58baa21e423c465d8022025c35086268c7703646eb462f880e103c90f4611806600c477d45e980225f94bcd43398cd621fc41a84a328a104e610f831906725a9c09c45b9852a0a4c8ce44fb9f763ec41488fcc89eb00449ad932089df40cc0c48f50868b05fc0cd92c0860710241e842d1806a53ba14cc14d026909b625784a3192901b627d86b109e901a6008807d26ca08fc396403f802203dc04b93650e5900ee30d9722802f060cb3e4015862a34b2009cf0d033e3bba008c01304da005c03680110b7201a42f7803b13f224fc4f685f1002a27ca01dc03b124609b4494893300d217bc49f803f0fae263a034c0111336198c49980130cda269437186530076248c1c082c705a100ee136806900da0044173801311ce00ea145cfdf242e0a5c8d5406f8dc60ddcc22406b8c9a11b202fc6e3307100fe008899a807b068c0d5906480770e341454011926600444d5806d00d6017c1a3826d00d2005c03783450e6e1b8c49489a1007a17bc14c898f0c2225f4108899512aa1bdc01d803f05da0cacbe38205231613bc80b4299934200f42f7829912aa41dca0e95ae807b24fc4c785e904da005c036803d0606265201ec26d1252005c03685d1042200f22f4c26d1252005c036870f0422265401ec955065600f21a2c01313490c0e10793a480bf004c02f403d840a456a009c933002601ac01e806d06060d142f49173060e0d0c8ea45e9860601ac036871a868b0c0c009806b007601b438d90328607004c23f4299860618ea01cd1b51e8609ac8b24019831205f478c4015841e5e1a009c015002616e44f7826d002e01b4037820f00321c3cbc38ffd0c5d006600a806d00260dc42dc89ef00de18ac00c867d0d4a0b141368929132a25b44aa82490531006600a801306e209b400c89a11252) (ReplayFast.packedGroup 6 0x634cc2982989753054c0ab81592001126e324864309352e8e019952c969303c420d96b2854f0774153804f083e170c95d827112865a42576c50301fa4e2a552c16b0a9929f639b958694d73e3485c819f20a927ee97d94a52365079e11a81e689b314a426c92fa93f3564492d92e493eb45d48ec8307207126f65d789bc93e7137c383949493df3fd485f81891e3d27b689c903902fa43ca0f2c1e50425279e1cb8a46825f04bc8628199033e3e624efc7010dfa1bfc63449dd8b0a43fa4ecc3192aa1275e814900f1ff63c2c80e8feb02fe1eba4ead12523ce16148f249d38b86566a4e8c4310d0a126a4e7c04f046a01f24e6d48130dd272e0dd8352938f47ccbe991f8839305540e449c3975e565a4e0c8c9307526f6bd295e5025a1c2cbd549658fd60f3c4b243f1894618da1f6c70d07e20fb4a0d49bb895e128454049b9954a29ac2518a7c84d709ac2da8b9484db09b464784ab191926de86d90ff0d264412489cfd912263d6a4d9c037006a00c479b49b193623264638839717e526c64d88bbb074a311a4d8c39f07362ed2284c39b0a1106b609881ac92db17bc4b649afa23e441c1839004935701ec03b854c935340ec18391da934f16d42059324934b0ac49e6864e93471bfca5349a1895e2e8a4cfc6e306ee513a4ced16f23a20c1c815499b837656124ccd0ad29fa453a4cbc229270d26562c688b50e89264e930981e931f01c419e46db8db6625a416c82d089526361e793eb268d262e384919126b262bc396498780f251e24c1c655095e2ea24c0d3a319dd13b627692fa92f75a2cb7649778062036c996497181ce59a214cc14d0a7a4e5414c496b81ba5b1a4b4d85712d62ec23c4d6b108921e224b3cca9058e2efa103c5ab0dda1b4a003c21d00161e3c05e8005000e081a46fc39f29e92356b9b88c491271c2c30988858dda1cb2439d313198d1f36375861525ae57143e693350e5610840b6803e90cf60ec4338c6490d708bcbd648498cf6193a414c42309b9177e2ef92908f6b0b1cbb047af86321e922dec031006a00dc01990131dfa11a4808444d87b61ba422645bb8c361a8a226c4df110906c60ca8993133e06c44d187b50b7626043868985006e00cc2b4897b12e2237c226898d0b7a2664333865512ce12bc414882d1036224c03685270dd656c439545bd8e1a4f4a226c031006a00dc019934710e611fc3d6882d10920dc40cb844d0b0a01b20d8c7b50b7626044c288d5133216f44b887af10d606c44c6486b91be1c344c2803700021bb49d18469120e07440dd97a50c2116f632f886b0b7a15ec4bb48d58ca600c4019897b11be1ebcabf88bd0f5a065c0dd89068f6b16ec4c087b5130d21ae41588bb13051ed62be89a9267a23143b5897b0f5e52e22ddc98511aa263401a87b512e225a44d1847f0b764d1c4bd45bb931a25c42dd8999006e0004018886b10e620bc416889d089a25dc24e867f0d522d84c3a8f548b7716ecace89668f6b1ed44b48987914a268a3dac035006e15a43da89a291ab23544c2898b1346261c4d485c71332263cadc8970931f259c413882f113a263a4c3c98712f5259e018803712cd261e2948987006e00cc036498b930a00cc4ca89a9267a231c40d898a9307197c4c149958e0615fc4bb83e512f61b8426f927729425e9a4c7c57f12ed262e4bd86e12365260e3d787449263106c07884d6924f02240bd4195930606543d7c8df070624c20cac98312f61b840ca8971131615c44bb419592f6237c3708993006200dc01985650ade260427c884b0f5e06540b885712f5e25dc274892707ca04ac821498b8cbe16f497c8740930f56ac42041b18cb206c483b49839346090c4cf46518d025a8a2ddc6510b7525f645392ff27d110f6098843d250925d6085966c92e7170c884496f8c364ea2286c85109be1434bdb496d864a1cca286c31b0a190cee1d2833a92d300d401b87b48b7700d401b85f10b75259e257844c92cb567492841b1a73206c22dec031006e5dd20d8c035006e1b7c2de4011802206c24b1c01126cd257e008939692bb0044c4945c78022171a3f1c0110fc5256e008934092b30044bd142c380220b0a402c0111009255e0089382812f004404b4955802256fa4a9c0112b6510e60088438918700444614099802202624a8c011251d253e00893749123004444841d38022074a4a5c01126bd25260089246928f0044924494380224c124a0c01125f900b6008802c80fb004403e493f8ae60ec249ec57303a124ee365872e9273018c0e6433b840a24aa169c14b06760b4a3e4c3ff0f9124dea98919884cf3d441339172926719f4be0492b911e4bfc9bc4897842a51fc11a87328dcf169c37382ed112d24a636686c90d862762493c4e709c60fea492d501275d08463458683042120ee008842126a112e69b981ab034641d2052c08101a21e143c7883b014a030416384b88d67012435947998f3254c21a2c1550689248e06c8dc28f4b040c3d2400f844e003a037c2ef00dd24860249718923f13f4c55453f86ee14fa2dbc0350b6d18de32d97b484df194413742638c6e098a47fc6df11fd239e33f88e6923b560400042d180920b423d8c3a90f61246e0ae967892331b6ca4b44e587fe371a1f7c4e507dd244e06895a4921305940b3873292071b94bce4095812a4ab247fc7372911)))) (q (q (ReplayFast.packedGroup 6 0x3fce83981ab1f513fc689a906f034e43027f7cc0318162ff417e8c169f13052c7db4f2b96ee0062583d7390c9d2c0eb9c8fe6886f10dc2374aff9e562bf65818b0715fa2c045a68afe94ff0e3c4018c608ccf199c3358a7e81f3273c15980f89dff011485340199f1200640bf8efe9fd328242518a069e4305f40c48f209fcf19242354fe58c9211c27f0ca1d058e28927ebc2972305045e36786cd022d3f0603380630a993ede18c80069f6306244dc4fa3b0922c926eac0451ba936563178d952db53e3603d8f8c9f430124022906c9f2b01d403885509f1b01dc2a84f23825e4182108c1dd04213c5e0d8932e9e1328245058a0d141e2d3450c4b3f895212cc59f4ab39e463fe40bf8f089107060c0ec48039006220c5598f171fd93e2600c8fee9e373c6c0c48ff09f072814585837d164d3de6183813892f325e47bc8da69f030e3446192b49ef3638c6d0817d1b493d1e7a38b6a9bdb297c6f68a2e9e273c4c0c48fe88b7316e427d4f7797fe24327bad60509353db650384af141d3dae59085f1163d0dd61ba838319113d5e0c48f568513192c1444d1f84ea193a683cd071a76341c2518d1e9ecf192c1434f6588d602ba743d02d02fa43926ccce871b324032743d12d031a062c7844d999b323cca692c5ff0bf2349255ac6911569387e70f8e8693770454c0a49b98d2226e44dd84ab14c92ad6afb8ab49eab105c1fc4f478376386a797c1831e5d3cfe07c96989e630e849ce49a9935245da5e0d08d23a20c748c34b8d97820b1c5c64f05829e4cba6cac40b080a48626c6c6532b6a3c126c2cd8d1b2a36126c9c14f1b253c1637193ae9de700cc01b80311e090786b6081e11de5386670c8f309e7348b41ff92249bab01246ea4e879d0e3f8c0a5900099e733cc0ce8199210933ce86a81a120a930f66798c3d19d93cde15483ac9c33037c70c4f319c32038c06d8f2e9dfb00cc01a80311df93cb61b186d296ef2b5c1638ac696df12ac2578c9c96d72ddc5b785f916d53b7e76f8225045a45f2795cf2b23ae426c18c919a9e573cac848831321013cae18a831d2319326618a87a497ff32645ff4b778bfe2dda4a0c229043a442a08bc117128133ce2ff8cf29de3069c85e4eef808a3bba359cb2b163918be07081c70f7a1efc3bc86b30c5d1ea601b80e10f5138760228ef0992b037c70e4bff97fe32547c481ab20a53c66b3f82e29bc3378470e4e1f829e387a786c3550da537860718de09e0702040cf92c1017a1eec16396029deb033c26e8e189de716c436947a9880e4e1a132c26517291ac6358878b0f513bc6024804720fd3bbe02380431ef13b7e8b5822723d13a4e0228e929db33f040d08f7c9da3010c7c24ecda22e435c0cc90869d973ef486d81a521153b06b5294cf1e313ae688e8fbd033e422a74ed11d0332422a74bc4b91f9e44ec0cf90a09ccf16d428f4def9cce37ba749c0431eed2a365d48a8c9d23417c0d090f09c37386c6714e8782a2053c0a390669d0b1e5c3c396c69d0703848e24e639eb6398c7ec4e679cce066c0cc8f649ccf3f8c0d28f689933325464c81a303423dd272dc319066d393e727923f080a48ba727c40f080248e2720cfbd0f1a3d0a70cce1901b2038479f4e199e52037488b4c699c323e740688f2881af31a406b8e40965712bc2558b2a81af037406b8ef09c833cbc0688fa498d3036407080d31de9276663489d89c7f431c7d581a520e938ae83190ad1f0e5a1c8544e259fb2067c8564e1f82aa05247f240e58096039403e4e1da9da52bc7db4e1b8bf2601270cc0d901a63bca707cb250bfe2c7a702cc8318f6229c63f4e0393be4bb2061c0c301f137fe7f29001033e3db26f9d0ff229e06648564dc3829e370a6f7cf671fda067c7f0425984b24f9415e4de5894632d26f0c0d51f49259e4b38b8b09462e324b3c691058e259c2518bc09bb71194b444dd99f2a067c82e4dd7829e07126eac0431f05374606a80db1de1372e07e81369b8f42d40cf8fde9b87054c0a390709b7705240ab8fe69533012454c4db797260b1c5e34db380fe580a6d6c291052a3daa6d1c0f109b91bde3c986f69b3b14840a14d8f92d22f426c5c6ed24dd35b602280330eea1e6c2a684fd112935ae44a94f92a65358601b942e93b7140c4ed4d4d880e4e223c4c40707761e226a4c64908d92ece5d991af044645aa5d9c2250452458a494d193043a46c2058d539016102f60e2937d0179147628e8928887b1bfc21e4afb97662bec1d28ad897670ea45d94803910606344014d199f4242f40d29068956706140c38efa9107220c5594d09991e3cb264cd05b217e067c7c94c95992a06a40ce81a71eed32565ff819b03323e02003c293000d323e0bf817d1e153236158946082732bbc60781bb145d00360a58138800b111c2788005001a1e2263ac21d045241ea639c1d10b262292638d23d1ec211249154c6b9f7a11dc8e14c699ee611dc8224267844a08a48b2403980723ce413349d9a0523dcc7fd8feb203a052c4ec4c6383862afa5d5c88d175531865288a5d14ae29545298b4d14c1310e20d84dc97e71bfc52046bb873228f2225c65510fe20ac22586bb0d291f3638587cc9287250c95a4be7870e4bda1f3c16901ea0f9a5edc24d0b56193a27ac6cf09e92efe34397cc92c7012c4b14bbb83be07d25dac103081a) (ReplayFast.packedGroup 6 0x420e19e9750a0ff560c34c506fa2ae3d840bf91029a534e44a864c3b987634a281bc4252baa18927d8c0ab07213cbe83f8afd95fa41ba796c9a51e4d3ae675c91cc9e43036c06e91c489df13bc8974f1ba7823c1e64790831ff53c0e3a6838c9ba33c540c48fea802706240094885ac7e549c4424c699ba231a2780c18d03163c2a75ccf03216538960a781491fd5371e2518a5093af3c6c0bf817d1e01250670f89d7128209b487090f904521ea26cad103209e060c7b04d919b223fdc79090c09b233644790817f1e0d3646797900884b31a4426981d11e7107960f2969d04b12bfe1bc837d17352bf685691a3063247924c5d873225d07962b981e48b871d8c79641e585ca15cc0f244379ff2371c75c86931c490b9e0b6854c83cb1a4457e825903ca49ecb7b81e504b21c2417387230d2210942a68fad022a49ec4d584370eca364449344378ab6022439187290e121d9c4c5855f0ac2191c345820725c242ac14185c31ec9079638482e70e46096434884250a9a3eb408a87292a862a9493d89ab0abe156cabd81e506c62bfc21b817a95ff09641738425154a15fc2ad8f3883cb15fc9f8855b0e124d646ca898b03ca50b457f4007a23a3eac8529075000e443a57fce9715fd0b9e12c855b24f626ac7d8843504b2429c3848b03206e1bb41738765216a02247b297832c7d42d644596f685cf1a443b3868b05cd40de4d59036a15702241ae817a9f6309647d890a784b2429c2ad97c8a14f074412c954324f6429c2bf855b27e2366438e89b91c49429e853825921561bacaf950ab93561c248c44e259c4a453a853c70904b21a443b3855b0d1626ac93d82e785ce40b27d8d27b2a413ce68ab8f61247a3ec48274d958ece156c9b64aff8d662bfa317c62f2db6365479c50a5a24a41d418c910e9fbf11cca16846f08660f7212cc57304b13c26054811706793a760f1820e9c171ee43dd878b26ee533c31d8ef684b309643488afda4f615fcc534a7f825e28123a3c6931fbd1ad60be818b21d50cf613c864e803300643a3425984b205b44d5833c84b30b9457e927b135609643488e0b12ce29fc34586b494ff26ac348825905ca49ec57e8e0b2b7229fa705ce7d2fc60ba253fcafd05ca230493d933f135609643488967175e15fcbf18a7e95fb49ec99f89ab0d220b9c57e96bd2906414c5d785b914092bf617282592b723a74b2589ab0d2249ec173896704b22bf43b28e0b2ad2517c12883ac9c17096421a857f13561a4493d82e7175e4cfc7e094831de63c24baa894b16ed2bf674e857f2c9649ec5d7933f26b226aca41821517fe3c2457e8e0b204a433418a919e9d3b0b9412c95b9175e09642bf84351d3a1d9493d80cb13561a44173933f29063bcc7848f8110053a7693d80cb0d2226ac173933f1c320b943848baf26b21d9cab5841d0a9a05847798f09042a42422dccff9136e16e40be8e9c9283450479a911d218e25046a6509388e6558423782850866549c8164f819f020e4a6e4d8d91b91374606f8dd0a123275c84393be810f012cab98087022d42360c181851ea1421e4eb817d210706247925081829205548494de1a16a422c34990ac849f093c1424c95992a3782837d1c5234647948568fd901aa052c0035025863a0c648ee4e0ba142420c18990929bcb379465142598ae609641728e0b08fe15b2705c57f1c1626e4348927b18c21c74840906e9c172ebc2bf869124f6318484090251c1542163b2864ea103165c513507f9fb243fc0d290aca0f7128c54141d583aa440a837d4831be541b6154929aa0cb455c90081812205415607780688e3b281c38e8a0ea0a73fe44db81991be63a6434990b4a08f285c8639075034e44ea7b6cf431ec61a4c7ad4a17942e43d40d09062942f0674a1c45ff94223db450b85ff247d3296652902084b309642b982e492ff124c4bf4ca5a0a21a4c8244b8b83363f3a1b9cc07194a31e41b98b8a84b32ebc12c4f0382923d847818fdca07708a4997502da47a3fa68e6869324853e9613f97649de738fc63ad0131f36067c831425984b2163c2ca85970af231d4a41811a98eb48f48008fe884b315fc12c4c618842137212cd27b13561a44630855904b215b417482e70d165f32136cef3033231d47f58f151a9a429212cc9ab0d22134c4b3927b290609b40658259018d259e34885ad0b5662b4c58426d8e1249ec6308a270ada09b434884d312ce37665028a6b9f4a404c6ec49678e1249ec6308a270ada09b434882b589a63c8a136c9b9290609b4a8c80cb018e25e412cc68b056a0962136c6b314d609b41c3930b12cd4096a41902498c3229451394830d22134c8128e0b18c1409635989b91566546409750178476513280acf9b1e4a3c0c8315013833606647c34a6b94d6404c0cd81991ef5404e7ce81a520c9404607480688237046c8ab5003a1125d7486c47af8f5e453a7d2d06f1f4a06948604e9da0421a4c82847afa15a43fc8d187af23c93a6674e90da8237046c8814e0ba1fa411c0be914c8653014c70583291ce6390c71387af1d3137c6b0e8df084db1acc13681731f36418c0cf90c69e47453c824817d21fd06f67fe911c825f3c8c09781bd21892ace5599156a003413c8ab817d22053f5e0428e308b7326dc7fc817d209113ee2dc84fb1fae46da7fed02102fa436a7fcd29d2239)) (q (ReplayFast.packedGroup 6 0x13f40619091049d030e27e80a50886386425487291c3e08d42898e1d0476186410c85450e2a109406186110f5d10c621893d68953403c79a90c716ee41d2165ceef1de63864797800709520b2a333d0f70332428a136c23b0b7a08d410c8073084a285c13696c5004a031406382b110dd09b670e8e991c3e09b44a090fb21f212ac3e44611963a12cc78b401382fa004a164c1b101120b2200cc70d014a1c8c00c861f023611a42ffc5cf05025134bcd44899de6283c50484ab1bb1006628b80a50c3e151408d86910032258c244855b18ea1452244c0a50c3e151400c896318d21c8c08d84630b9e1274309857b175e1ca42f784890ab64a44848448986e2199c9ee8a191b1a27fa00cc0a5084a184c2bd8baf0c3e110c39187290a8a1c3434884fd059211dc00c8a171de6323421a857d0c9e0adc3474019849e006423b42c98362023c79f41b1822a05ec1ae979a8033374402286131e4600644eb8b3f036207242558b16849f387c70c8a0f141212ac8a790491eb60b2485640c39c3242444e780c31e56093cc6b44779c3e18448a7911d201e449479a90c720ea25ac11480450f0a35343ca9141002e25ca165cef308ed029634882cb014a249223bcc691c82382c3c642cb8a2e0b2caa0811b014a12241659697016a0a04a908baf0a4e1a4c2dc847725d617fa244c51702360b2caa086930a4e2ebc24446938ab620e2244c56908ef156c2bd85b913710b2e08d8f6d014a5a5c99f8e190ab61cc2164cdcb313d02962449869023612243868545014a15b437581d700e64622052c51709120294aa08f6c814b12242898e4f1bc2046cb548baf194a13f479080a5238a31ac8e18fbd0012156c7654009912a00243d040a59e4212242898e4f175e32946f08147008a5aa4221803309fa1d1c349923f247211dc052877905920b2c40897ea8d273c8408d8baf194a051c0198693045648bca9f87852d8e156c4db47478e8e3f62244c51709111f2602487c898c34ddc3dd989e904341140c48f58891312243c8c55b0235122608d8baf0a8a150c34884fd1b463fe483a84890a2b145471f44898d223fe475f8d6d1e5242e47ff88950f3a1e849bb8791104231840678c691dea629c23184750912444c272911498c35b1c2218c6109a603ac23a96851f3935b68638f3501b6184479a900f22b222540a3822b0f3a1e846b68a9926ee102c8a496c7237e45026d1cbaf0d2236f46d18e830332067c28a8f9a9d071a44831819b0a2a3e1a6d1c11b175e1a442a18dbd1d7e368a6e5c7b90f761e6c9bb968f026936f62dc8ca51b7a037c7414dbd9bc213f441c90c49b7705240e24da39e0e2812398cff909fa20e44db817f1bc218ee0a481030e6204d216ac2d5112a12bc31d4b77912a4dbcb6349b9941628645078a090e3b1b84bab411b9dd6046a2dfd27d2fc1145624690d68237145c08d447399c634e466142bf89c649aa12cd04308e5046e12c8b770236059cb97902c82372ddc12c82bf03a25a5c91e811b2a425f842bd89b88237400408d871c857f09645bb84e324d610d428a8da308de11ac15f86f10b7e40b26d1c691285a5e448164b7784b22a3634889258af662a2491d215216606ac7ee4849856e193a41cc51720a51f3e6718d3916951f065598a048f6b19a449243ef88020fba393c14f15190b5606c82d483631c540d846578cae1ed22eac189124514460a3956c8227044c855450f828e372a258c14f1b750cd62d68848845f08e40fa4211845e0842185c655061500fe210803e86670ccc19a448780661f3a238c655096110de33885d487df037441c41218dba04820f7cfdd22ae066c881403d83de00f47bd81a11f39096612c8729205a096439387290e1a1a442bd9547231109665d78258868b05fc6de425984b2628c1a2870d0a1e145c2bd951907de11c4a90923d00e61acc4b384370e460afa238cb03057e1c8c81643efa4d63bcc359923c8643285c7d042bf8da6045485542598af60c8412c402f857e3a5c0174321914a0d148498392805f2ddc8b28321005e46c21a2c8a50a8a150c34883450d821c8c1c983ef2aca368c22d954d2ae60a0419e84752956121c76f8fd287df22941a2838d0726094437685430d2215ec26d84d3050a59dc21a8470868b1c342a285430d221cb41a280f12aca368c22d954d139e0fbc23a8eeb245646a48e68037043a55cc85396c91fa50d16348857b09a61c342a293ab1fca1a4486b8f0308860d14a5685111d711ec63e087b1073a322a750cea11c8e37d47bc8e60a14f5a2c853510b8af6134a883c5170131207e8a4881f22813ae663491572fc23ae27e9cfd3209e47ac8e68fdd246e441c91544a989524cba7e9c04900863f4a883c15101aa1f2277fc0491dfd3f96b9c8fe48f071bb430f872c8c774dbc31d434598d2440c8ab904f1fba47ac7b096c70f060d1287ed69731523d92872cb6f247943668dc908b062a46c2190d08b0642408286bc0eb314d431644a90bd8f361ee46eb50b5a23a3eac06a80069c17405470581c49f43387c8079125229e41d489d8fa1229200cc11480e3062a1004967478d9f561e3479a4e8581ba3a12853c33d2529410ea16841d1fbe5e527abc0d301be3eea692cf57208530ee6928c3aa14b5464b2596a12d0210c4c204de58ca65fca5b7cb6f1bc9142656a850915a5) (q (ReplayFast.packedGroup 6 0xbac219800d06e233246428a5d19c22c8c1d085a502e6582408f8c1488ef00342198baf03a211dc2548d51169e16943d944a983a229746708c150b4a5fda23bc371199233ec6428c550dc2513a219c00d19f910c6a2194b887d753a483b8b9486530bbca0f42bb8dfa507a042c6ed010a59ac3c14259804660ba11ad4ff1ec1071e17688d8814b2cd42508b40810b00ec37693a3289a516a017c61b25062572006c00d014a573404285ab0b5a1a4401794c31e8e3932042c085014a00041e4800d31721a440e38e7d10da35220ecc00107923b0c7248edb1b7e38bcb4a8e12838f16ac2d686911dba071c15d94c2838f3b7400083c90d8e16ac2d686c10d22150c2a282c926523dd46f18d06814f36bc6d28da11b5207646d540a58af615f405280a7010a00340e3827f04b243920e3c0a7014a003434888a5038d02960538baf001a39b428b808509fa15a42ad85591f4a029412f8387278a08d406b832917fe1acc6c890491eb61e9c87f432985560eca052c69105c63c6414681d717fe1acc05242d5ac7e5d8a165d3d72cfd0abe157846e8593012c80840a78af6029a15dce1b095e30ea081cf0d0719029e006839304fe573404284fd0a2e144c5d780a70ada3ce2053c27f04f6097c1628371088610d4be493c50ab6199411a8ef3014e040c59f988e846b0ab494d41039dfa035c6ea84a922f23894081865318021dd445d887f0d2e089c64790ca838f189cb4b93450aa9029e77980d70952389408182350f02071c05382ca855f10ccbc940a79cc6029c20084ab1e163c540048ef6853f0aac15185ec83af0a7c155864e8237189cc2094de807f1c342a2803e810b1a4400684210af62512009c6532e0e3002006c11b00260034c588421175e1a4475f98690a2e156c02984fd12f238c47268e15033218ea017c5ab0b5a1a4455a94c2801b004cb9c86430c9616ac2d686c10d2213f47d698c1084a3ba481b89cf253e1c5404281c1001a5a7499f96f707120d6415d95432842387c7468e4d1c2a3a5c164802e801b004c04281c10d225ce436085ad206e3eb421298c11dd2145c0eb800d09ba02d42bd8b6f1c4e36e4194817f1c8509b6c628a1c810b1a4400986c113921b1c36780850bd20e32042c11b0ada003600997390d221b042d690370a2e1c542128fad3182273c77484fd03ae15ec26d8d491d4e39e47188e152a320214006424fa76e0a4414a8fb2814b4124489926d2159004e0e88012811f0be41c440198032023c0d381a91f0d023e7cd81ab20c500667e790a1034a43d2009c7910d220294212811b00323afc00996412e5e05840438ef3011e1a440528013084a5cbc03b862d0e26046c00c964102c2021c779979108d2093c3a585fe849f004c00c811b2d2e1a4405284252e5e01dc31684611d7e59040b08087192a05b40a285270a2615ec4dc90a71e4617741364019814a109408d80132c821a44b97807702da058431684c10a2a00640478df3049e12bc239424f9be6093c6718d391a1d093e255857b1939006634884252e5e01dc31685d102c205b40a297912d2e5904221843108ee11b4a978efd0032093c50b40199c3213f43e782d5055e011400c8d9113ae12ac259851304520fac410451589fa3bcc3e78515011f15ec04745159de638640a28691088612a400c90871b2259ec25589d1162d13060098a8c849f11741278c8d01960adc583424fa622093c43741039c4a1e2c3cd8e2b026a22540818ffa85ab422c86d8f4320420b548e2448992d2603c6c743e987760ffc1f442cba1f64114b638f588593037c16481891e9a3cf47db8ef6859340a4006901c855f037c7f590631e2a3184b6342358f721eec3cd9377046a5bc46e58f86846b3c2c44a8f148033386400c84a9038a1ee43dd879b26ee08d47f58dcb1e1508d644a906312d63c52009c11b0ab6004a07ccb0b15de2ca4590889b15ad004e05287230a8a22b40098691175e442c2bd808f16de37ca047c6b31e46281200cce19215a453c31d90fe8027046c2ad8517023602945d787291c3e1a44212808f1d7e151407c896318d2006428a8e991bde404c009901480331a4404780a5084a151400c80f90c5208d408d8ebf12c631a45d787290a4e15a422c89b9212217747c0424f855e3a7211ad3110982273a07cc08f0d2215ecaa3408f814a1c8c2a2870d084a023c1648517003202943488425011e18a43868723175e1ca42a28715046a3a64779851301ca0c84a51857b0afa03e42f6956b0d0e5b1401280cc846b046c2b4808f014a10942a2823501ca325408d8723175e1ca470f80190d2218a4a51857b0a261224791824f04db001c0618ffc849f273c2ee8fb106b655a2061c0c313b108d608d8baf0a4e15a427e84431c3212a42bd9179163a2c6438e8b1681f30d5407c83b6811f145c052870d0e462ebc047824f010e3bcc11a424f811206c211ac08f014a2ebc3948e1f046a021c64a800715fa144c4ec8a051ffa030e0be906321c23e6c7db90d2811f046c061808f0ab63bca047c0c30e1a02943918baf0032023c70c823504761ca42a28df30a26093c80791251e6a431c8879109313a220a127c235212209b2061c11b014a2ebc394823b0b7a08d410c84430186156c70c8e1f21220b2a061c70d014a1c8c5d780c3011f023c0d840c39c32029411a84430e52) (ReplayFast.packedGroup 6 0x3e2a259cf930526433a254cdad20320a4c7b744778cf60264c2644338c86633c351443181d61c62217c67d0d510d4e0d481ab20c10bd6202840b24390b7e340940b0d490b2682b8f8f033e42ea0e7c1cf0342067c7e641cfa13e068c7c241b18362446c06d8f328363037c06c8f408133109421086aa80db000420583ff1da501a637a86dd297e0caca47404198960cac604403f801a150c3868545008201a401f857b114a0074094801b00c2070494a933f009a00042d585690ab601b40d88979013223c20d8c9c513c20f3c4da403f80d22294020806903a2070400086430d9a1b3c2d586c10a8a1c342a1800d0ad201b461b803f0c4606c413981cf024e49f47eb8b31169500fe352803f0d4506c63218c370d9a1b3c36085450e1a150c2f7862304e606c40e7c3890bd2441a0d8c5ab024e49f42bd8fd705e901b600085ab00da35446bc83cf1a4101a602080010b5616b41b881b1039e01a44f289c513c2278c3708659079e1d044da88b3260e49344df86710afa2454001928512c101a603482c883ff3f5c58e41cf808207441a993390a2e073c00d801d02f60d640ff42bb83a23a820ffc04b1d2e24320e7c5430a8a06c41a98041039e0aec2bd857d00060dc429382df03fe13ac2184353808207440348321809a012c2ad8fd7121901a62b680410362150cb0685450e1a192436082df2ba601a216fc6430d4a1aa4266957c85933bac02040998c861b3436785ab0d82617c2f7862304e63f5c04c8911122e50a448742738592258c35441b1801a3384020800d00db07442d28e4c808301b42a2870d03620b7c02086eb114a5e6ca06835b0e5a1a74ba2404185be06c403685450a86138c19080610afa09cc2bd804109aa1a7c935835f254509ce2a1854500da0b7c0d88321003602b400f856d072610d4139827b1116573c01d963f2ad50c86104839285bf06c403685450e1a150c00682df0dd65734271979b295a0d5417d92c305922ffc59142df836201b4006839304fe2ebcae684a9169e2a3c0d997e0836315f403685450e1a150c259838d0dd622941648e6d07120b7416c82df04120eccb4c804d03623dda17acb19162a2c5ca148b1e85770e3c104c2dd05be01f2042c39b18a901b62be806d198610cc10481d10e1a1bac2bd979b27ba2ebc03684e30a8a150c15d8387295a22b41aa8085085e0c8466742bb886615ec036854506e20ec42178b1918fa294c65889cb17850826036852719862c646668a53181606ec26e858a83ff2c6463e8ccd113e294a036c4330a8a1c342a1806d0dd64f74bcd857b03fe0aec1c38355010a10bc17a87392fe2328c52b8cb5178e303c5c9820919b90aee0ff870d086601b4375857b2f360bac96b837106a62c7452b8cdf19020aec65a435399ce07fe386843300da1bac2bd81d12f364f745d784e30a8a150c1a981ff070e52b44568355010a10bc190c6eb27ba151438a847717fe4f2c35585130e520c841d383a917610c865ff832125b111de39c84c5162a281456b8ac7163e2bbc33a820988561dca0ffc545086601b41d8842f06a607fc3d88208885f4b5c34086a50d52188c4b1940a841310cc036835307621bac452857b03fe07449ee8baf06e210bc1048a50885f06ec802811f0ab65fd460142099492293c1048a2483ff1c34375979b05d64b5c9ee854506e2131458a8b0b164212849cd86fd0b5210ac33a93130ebe232446280b7304e496456381ff26c62b5a1a9c70d086601b437593dd0a8a150c1a98387010a14546578c1b173a25946774353886601b42a185450e1a1bac9ee92d706e214545318cf71652322c0dd847706a633bc3288bd080db10bc1b88ce719ca2c74370806d194615ec32f8cb50e8222cc926949918a101b62178b1d19ca339c21983710a4e10d42608c812fde303c1c98a57178e222c08f83a90cf6337c98988c7118a206c3b5806d20ee0f249d18cdc89830e8492b817314ad10be2de843306e2149c21884c10af610bc37094b9117a1dbc2c581bb149e5114528442f983215b40e88baf22f210bc53044eb8bda52e445d88b3117a20d492684eb0ede31eca348c788bdb322465e8cad0942161c275885e8413128421580bb0cf21d7c41886b9041113062de843308620dc421a916109825fbc1c9888b0cf617b4a5c88b3249a52ec99e8bc88bdb1c341c98251175e074421a84332fde458465e8c1922f229845e7811f01760ea48028f6906aa546406693cb228a11b41428025110913061b88527098252e445988bd09d61dbc2c581bb149113061b88c89197a45e4530838f06a6568c5e7443186e22c9ca5c88b3249a149c218933d093a130459045bd88660dc468186e10bda32bc2bd85bc8bdb1c34271838d183610cc594843522c207445d7839314c65fbc65f82510376047c5e8900d0176145c2ad8f691fc63fb4a8c93cb0196069c2368285200a59dc37681028b7b32fc32f84a10e8222ec415863726ae0f244c044c5962e24342624515935a131465f44dd916a5242262c67f098a1a9222cc4590d511316262895c898319ec30a86a688ef333c65783cf0cb616a439d8671094250a493c84770bde09245ab8bd088ef32bc39d8ccf173a0214123974119dd10ce386800d08ee1bac21993dd2f3612cc1aa857b18aa134c6708b23195232e41d3920c89671c3423b86eb2f36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x93c31c4d8f84a2517a6c4ccff18320cac62c4d8586ea276239ac73522492e7e1ba8b9f017d2f06b898d6c86270c4c5e090950632465235ac6b5030a431a6b6c4ef1e023cd40c7900e9acb06047fd4d51a09e440c0c292009a9b372471b4d498b0a41348804d4393aa42d479785851fb6472485789c5234d349612791b9230a0a5c7de46178e1a5c0c292420f841e185c10b4d21a16646a48f591cd138a3f72687d06302fe3c52685c40308124882684d10102fe3d7a003cc951c3e06f40038f22862b08b4113916686272f0418a831320f9341e077976503825daa4bdc0f112f533de67195eb181d3296313834d280531d61488c74843b08a410e4973880e100490d44b1896225ca0c1cf4f030643a231ccbb10c722f324f8c24d13e20a1264dc6f53085323e19f8fef0f3e26a23f9c12d00ee01e43168fad0fe5311669c8d5092e7370c4b9814d1fc52ea638b97ba843b08748664781988a1e024f8d4b325a20ae2393c727175227c2179c2f3225527c6890815102aa402a29ec4030812486225bc40d096e27c429e4c8da24e438c0be902a990f1b8ca3247819d0e44a2179c2f321cd0c763c0817f21e2434418e905e98f7592471d4c75852a3eba637c5c50a492ed62c28bb4988b31140c0818b1fed3116860818520112f7e6718d3917bd30a66148ce2935b321c1958c4492d325a44d64c6b881a178a020c041197514f6206853c8307060c8184c6388b6420a0b1d61b02c64b24354498f80e6263a630c03b04f65a8a51dc70314752eae9748635175526864d092fa987b01d4057437f85de0dfa3e6c67b0f992c1e6658b0718f930ee825915103123d7261ad5fd025613a49354c2ba3465ca48d04c278dea1b5c29b4bdb993e027c5c7437586ea300c1be8c18967f2cfc6814ba59a86309c6858ba5251234da5e4c0b3016a5cac7d28c37004a008c03a80730d5619ecba5862a977b302c665832b18990b1e1638bc297332e6494a8b9b80e204b25ccc02102552e2689190df204d2dde813912303123d2a5a5c4df24fd173638385cc967f0e0c60d49cd8dc6305a1bfc6e906fe2732237c4c908dd0fae1f58cc496631a1cbd84b2b8cbe3272583d54518992bfe1638bc4939b169c0f689cc8bcf1bac2f34afd90362462572c249073e545a12ad12f1ea205fc875420d84aa083256ecf612402063c8274ad59b0a362254ed74327de2f921a7c34f05992a3634082d916ae1aa42f7849d1d512a1e9b593e8911f5cf43ee94ea8a171bb4395431b89be0f9438188bb117221ec42897b7114e223c18d85ef27da142a53ed44909ed26e64dc8c348d0b1a14baf44f58d024f5427a40578dca015a521c70b0d0e0ce632a833894470f9421b45e79e06179a50bc5ef086d1fa626f87e8941f1b8c53e45bd8dfe16f226ec27f214e137428a49fd816a4a543e495692ede023423549ef9a4a451a4f2c2571c5111de23b86a891331c1c178889893c7594472349e1ac5a38ea4eec68105b21aa24ecd033225e05f487540c39b6e3382003c0c3000d275e9c9911c93a30084057906e8ea70e1c3a949cf9a1227ba3d3c7a72401272e077827d31cd26de4db8ff902fe3db2358c0430d6126d67a991b901b626d24e2c0d51f1126fe32286a293730bb463749b5a37242847e791dd1f12467a4d6cb6f19c1269e2b189818c8a10d4bb549738962370c805496b843e08a48c2496996de2e624b2cc0129722d3a0d4c1a92009258e00083c91a9125864aa85628f3f30f4675879f19f1244603c807109b50d4e4888ff0834f069c7e6909f034a43ca0d3c3531f32069c7c241a99ed206a47f640a59656029244dc89b218644dc0d390708a87150c572494593ba431a442c885128a44da4acc41b077d251644290c303523e9a4a0c61531ad09a69008269239924961d08c78922f0a4410e8ebc905303dc3508828922b1c9439086d29227431c7d581a922752446488819d0332426a488d0ef03424172487c19b03323dfa44dd09d1d21221644290f103363f2a442c19d03463e5a0e7c1cf1fe65f5a441c7330e5e1bb4acc487987c20f7c03d9674907314a454e482190422a42418c411080a48c2299c533104314bc54347c981e21f24b9548118ee644647d3912120e23e2488647c9a8be54e23d9d2412166140c91b437b94962af41bd8a228f5f362c0fc47a7a2ae062c8274747944a61443a347838dfe1c045204085810a1e0a3cac68d17b51e4607895208f1b01d4771478398aa326c5bd47819e923c4418c8f3a8ee71dcc06f80d31f711dce88c80d51f4d1b7e37086df0dc630aa3a3ca1b0746291a398c9fd0752289238cc68112b1083610682bc8d271a4c38c8b128e3b1b5ca64471987522ef2349c3a130b91a3e66e8cc3079e328a33cd073228e140c8a846518ca233042998cd6868314cc1a04085810a3212328c52f0a52332a31dc383181d18de33a86e12b8502fe05f8a6117360dfc60c462995fe2e241c28c888c4f01e49de4619844e269a308c5292e8517fe115932c820f041cc0a4275897e4ac4bbe864704ea1aa22f6d4df281917a66728b93070a295a2dec6df2b8500be310802e8a8b070c17e8d648a872b7456982fd15a9145632286a889d713ac67c45139e2641ca275ca4b18c6290a26ec2792a72579a266caf910f22c2a262d5390d51130617683a5269512ce2598291052a) (ReplayFast.packedGroup 6 0x1bce93e8127255201dc10ac21512091bc627e855f06620e4c140825f2a3a03e41ac81d12ae61bc4a5685231d2e1f9a1d2c0f909820d7c198951d2ae60d640e8954326c2131433e8e97067e14248ee8ad716520e9457c44c186620e4c140951d01f20d640e895732a421e4403880cf1c96049c26085190de61c9cbdc8ce31a722c744c28e9729a22ecc920923d09fa31aa379d5430582003474b8b2289830cc4a9087910726547407c835906be5a5cab9936103a21aa408d86ab2f7219ec2f784c08cc715f4a68425984b2338a245cfeb033e3dca198c48b03a20cc4313cdc11c9a05fc718448b8662122c19f850903a236a2245c331091649f40e8904703a20cc412a80f906ae0744245927d066241bc779886f15ee1564424454383a23bca245c1d1091514265778b2506562be2274d3270b0113767a290dc849f093c56b44b39a1e1de44e290d302fe3cf2164c2c909663e7c0d290668967066c0cc8f7c89170cc478d44818b5616b4312879f1dd9063e7458da71c76063c6ef43318ab60cc2217c1b316450ede240848b2fb50cc60e88132863b39fc723425996ca2d9c6f28b68826757f4bf040f981f204cc1c48259062b07445cc86b4826703e41c4813284a7325c6858ef120d1070e4a291008037008c00d802104a61f8a099c1d104b2095207cc0f904b20744099927d025a04ac5d795e500f201dc0a2802709d2070c2d58001038258bc0298d5930fa07e401b8375076e38247568eb51c0e3ac474796330a060c545d441c3826604ac2748021025a01c45d7927d01f209640e18981015e55cc2b1926908ce0dd40e8924b1de61f3a0e1c25901f2074412a413381f209640e886b4823719f4bb580f12c1d03e6198831d09ba03e45d7927d071a1d2c0e0825903a227642ac97a5025a04acaf2807900ee01c4014802700420f64057811b018e04cc3b087630e1e5f349e287c52baa18942a14133825a01c40958021018e49f41c6825903a2160477987f30e26070c9fa8b6b1b95046e010807100ee11d42bf984102360314634813286630c7407c838d13b2261c096431d81f20e3418e89d91bb10c7618e84dd071a0704198867d085e15649e2433189ba03e493e838d0e9607041b8825903a25e94096812b2bca1bcc03b807100421564bf483b32b7603145ff83310912467c81290a0863b0e3426e856901f20c74096857f0c4d0c7626e80f9175e49f41c6874b03820dc412c81d12f4a04b409595e50de601e403b86270ab25c3c2bd867f30824f141d995bb17fe2034198831d102103e626e838d0ad20e340e084dd01f214243b990a5050209fc3a5825903a2156419e84b30d061a243b2857d05ca198c2dc8cf9160a311444280a52475198e3318625015e173c012977e89670e340e88f2312d207442bd984105ca0ecc2598b09136220346a4477388ce382a004d427001103e61c6850904f213740e083710ab25fa419e83350cfa0ecc12c81d109661ec407c450984b2074478d44dd871a09640e88f030d86142493e8baf09ba04b2284c25903a2400226ec0711c2649acb37843b0c4e5ee409787ce84b309641c4855b095b0744afe87a684b357f40e8825907eb156c3d3425989ba0e340e0856104b2156cbc181d1285a3594493827f0502429419e810d07ea15f42bf87650d161a0c17283fb1baa348417284b104be5594aa6954729560ff499187c5095a1894328879f191e1dcc8e38917234912b63128ce31ae230a469c8c451aa626a21facd65124e04342b0838d03820cf485282810112156c78186bf285a13742af978313ea2efcc2085810a1243f42568dc9187a0fd24fac1d107663a5c3e789f528264c8cbdc848b2a9913762b0838d03825fa42ad97831e063594493808904fe0a0419e810d1b8619f426e8581095a504c4fac489076627d47f74d658ab60744bf049d98ad230d235ac9d90d6a35948074e13a4ce1d326a4cd4922a52c2625989131a922c22705c0f117be122cbb544b3a27640f40be90f4895312cc0be84a89bc341640cf8f909ae32c243e74d219d2e3782685c1a1033a416264bd127212a06648714c6fa4d6189a5efc46709a52c266718d3917be0e7464b4b0599f235c46224af7819a53040654aeb88ce579a4dac3ff08123b3a4d3c6a90d5625ce33d862a920b248c690481f8fe250dc40f45d79e46342c4b94509ac7e31ba1dbc0f12d9a4ce44d3433195a62bdc57585d7161104ce28c80fb2b760edc7978509003246c486c91bb120a2bac582896b066204ca284c3b70032093c28489b48ef33e6c0bf8ef682671de43ba878f0f363b040998f7a9bc35ee43e746b38d662d926ecc12b1a9604b251cc07300ee553a2a1c0190f9e150c1458b6b19f231545a78b7514722db26e8c00d03c9372e7b1915902fe441212acdab04a9372695b83f49b874eec8b080ae9623101c75e41c399f231545bd81c3162100268a1900f1f5641d4a1b8009229136fe1108a988fcf413c7ee9157242a42cc8e6917f112a3d5c14a82230fce1e8a6c2c38d1b09130667b8d5f181e2f1c62884c119bd36f61ac83889b7300cc01b90409b6f1c342a094b69b5f1c34375847f007e1cba6d6d1ed20a20c1c8c04dab9b5660448634dab830206347924da9a24a43840bf8f4c89bb36ac07884151b5213726d5c6ab0d5210646d4c67b07e9368eafe906e8c73)) (q (ReplayFast.packedGroup 6 0x2bc6f88021014a4b0c7eb44adabf207fc212834500020f2436386430c9616ac2d686c1135615347e098ad251a1aa43788fe713c612b4bb494c68de3190c32486f10ab615a43878f0907251bc6683856c83ff07fcc6a43eba8c60faa36ed8f11c8d0d3636386c10db907feaf281ff041f0d140e841ff8de207fc18e89e32a120d343c893710f4e00041e485ab0d8e1b0439585ad0e5e50443a1820f0382190c38995f30ecd1c4e1a285808de307fc18e89e3041e00041e480890c923d9436386430d821cacb0798c083ff0d140ff84c109375b340e0962483ff156caff81ff068a00042d595b90d1d07fe4bc95ff0d821b1c397872b068a15b40ff857d0af6546438789790d661c4c37841ff92f20d1424d857f2b6e54640ff449b8b5a16bcb6183450b02126c46880871f5a05023bcc15902ae38e23b9ce511cf51d864618392801f1f0c40a800e8c5b39140a68dfc8aef011c0228e00868b18b42bb83448de739cc10d8e5c8dbb0594957872a8d07130418e45778aee163c77545778d8e190c360872b0aee5c140e086f3186e63022bbc62d0d061b742c8864b0aee1b3c1b686c10d8e1cbc39586430b5616b435986a931d11c4e36086c70e5e1cac321864b0d9e0db435986a9139209043218649072621d478446b384fe0e4a341c62d0ab61a2a2bbc6c11dd61b1c2c7872f2bca1acc341862d0e1e15dc077827f0de60e3a2bbc6b30c5a1c3c36386c11dd6163c39585910d06190c354857731821bca387c9e12c5a385c0c28dde8de75c140e080b48aef1bcc36386c11dd6163c39586430b221aa44e48fad0d661a0c3168649071e3c240a085770aea546437846f39dd6163c35986830c5a5a842b986f18d8e1b0439586430b5a0ec4a0584891c7a388c0be8dea8dbb1b1c32185ab0b5a1b0439585a30e5e108c1208ddd01e250441979627257e278a359c6830ab6249c00e8001079215cc044862d0d8e190c32486c10d1615242a3859520aa3d94354807312ce0ec40428eba8d171b1c32185ab0b5a1b0439585a30e5e108c6ee8791065e5042341c62d068b1a0c1a2858f0d15061eb248c7b1b4e061c70b468b92f21b0436395e50e5d1a0e316855b063a1b1c360969d25521cba316c59727b21b04363872f02d216643164639851234a2316c64325425d3c35498c08aa70434493453d84fa56a228dc0990aa50de61bc8385162513166f198c5172913062ad8978896709fcb1244ad863a54744f144618c861184352449380ce0194c3e4345868a391a0c4ce4d1bf205f40c48e312a3a37021a2c3451c591186c7086a8887319f421c4459892619fc2468439ae1a1aa2217d20f0b0a484a052c0a50d650ede1d1839d188d0e960658bfe866311643274315881a14f212ecd0922a5041e3238106827312cc85a4127824e03e409c83310d9e192c1b68abb03a209667268eb7031637e2107c0010792531cba88fe682730cc4093813903821b04321848127ba30da09cc3930662049c13f828103a2190c24086a90d4a39342fd98a50272630c51c84671dd5049e12c812706620c5407c81270a36083a12cc0f9041e0e1c1988b99041e09643a593dd066203e4107838704b258940e88127074a3c8cb138fa5016a02cc03a80730046008412e8969087218b42dc842e874b1d2c9ee874b179109660e881272001083e0e8820f024e0cc4ab986b524fa3bcc19f850923aa43840c09124842f25ac494420f874a049c19880f92ae6083c0e88393042e49f45d7856d08c2119c95a87651d2e0cfc31c89d51639085e198839304fe074410783a5024e03e4ab9825908c24ad4bf3821684b30cc41c9827f03a2083c1d2812701f255ccb13855912920cf410bc7650d0661dc10b84ac841f0e9409383312ae6083c234846703a20e4c12f827f0502146464a8259067e18e47e291b10e6a44948b691dd23ca478414a927d210200d41118b1084b30cfc1db8371024e07441989573098249f47798259074a2ebc1078467098913060e883a50662083c233846108d2110c09380f92ae60cfc1da873528e2142467b84c10b01198e48981a3033a3e6a260c4fd1de606ec5f48521103d083e1b883a5024e0cc4ab981d1041e382c260833f0c72438439a912523ba06745d789d504b118e60e8850919ee06ec48944c1874a0cc41078e0b03a20dc40939573098249f45d78a391de6535c12c84c58a122752260c1d101f20e941988393041e382c0938f2304a225a4bcb83b4841f0cc41c980f904a207441d285591f4a049cab997ef262a13a41db987706d2083c36286cb067e12b493e8baf025a3bcc65281451a862c72256c33f037a18e439a43b781f20e942ac97ef0769001e7798006874b0cc40e881272ae60cfc800927d1de614248f541278ab60cc409380f9095a07441c396f72ea25a5c379421586ca4212093c55b095a07441989573074a131437980f906b20e94093935906620e4c26080ab2a3a0d7cab99539076e551c34584db12224c8c3318214824f0cc4ab983a5098a0744379833101f20e941c984c101560a0423283b709b624442c08423024e1bc2262c0f906b20744aa18e9715de2c9459186dd1ba2074474b8b23164e2c9459486f50a6d0e961d281d1098a1bcebdc8472898b0cc407c957306b254741af936107261304262867b0cfa13a4379828108ca1a6c378c5cb0de1) (q (ReplayFast.packedGroup 6 0x393431387e285130784144827285d308f4a6b4289802216b42d58625317249f472b93ad03b2189c4a642738ec2011a0f0c9630022190c2d685af0ae2156c2b783fb12f2021c15298cb12c625e404398b9063a004400083c90b5616b4c67862500ea0e4c16c949d0196035c9f187130699021e00886430b5616b435486250a99000e00880032bca011c13f80ef1d8a01e403b843305d1011e00886430b5616b4354862531624cdc67c400380061acc22182bb063a160c00880010792190c2d585ad0d521894c588cf9266e078474088fb010e011c4f498d11ced021e00885ad0b56190c354862531621a0c000803700ba20fc25d8edc8007004432185ab0b5a3e94b5086a90ae6156c2b78625000662c467c9337010e56dc7eb40878b5616b45ba8b79308e2db2008c2890022021c00083c904e6164c2cc8fe70f890a2613982890b320042144c6f7051200442ce81d085131b04363872f0d8e1b04395801112be01d4950427383a20042132c0011caa16d475a40a5814a08b41108e68814b3a8c10f8e76803b00042d58a3514660f3c51840118022018c00e812904ca590c21b8011068a021c46e40119dd6099421b8e7d068a021c00083c90c92590c05295d30022595a052c7e704ca1b1c36084370e5a08fc6ee80a5084a39f41a2874f010e190c2d685af0b0615042a4978b04e6082482a80bf0ef109ae14480010b563adc7768dc104d63992184ceb71bf20c24732443784ca02940b6940c84cb0d1413280a5010e1b1c360872d2bf22ebcb2b4265868a02943948437088a099221bc3450d16192c21b87f308ce0a1c05286c70d9e16ac2d886c10e9e1cb4c3c88112d3a2032408c64b050e594c01c8b848d170d1432584370fe6119c14380a50e521a2a3f9c3450fe610dc4b180870d8e192c360872d2bf20a0c5cc96568fe7111405287293162636c04387f2901b0db46948eb68fe700041e485ab1bc62aaa132c64b050600041e485ab1d663a247738e611d8e09922a6d8b10a991a2e34584c48fcf1b041a2874f0ad91f8e38996da8f8b00042d587c48f9f19bca044345868a3baa37bc08700020f247f387c28a9b00042d58a8f15560f3c5384345814a0d1401fc541007d0d161a280a52bca059c36386c10b1e1534212872c868b1b1c36083450e5a57e41a28087318628ba366c0011c9a3b747328df91c623a9c11286f72cf91316325828500020f242d584c4869b39346fc8e3101fe30721a2c3450b5a16bc052803f2f161ca40f0808700020f242d58e812676378c55443458b1e029605298d4854b0d141528e70814b0d3405241e180020f2436386cd0b561b0411c81e0886f021c3e140a59dd6156c0528eea8483015400080370792374c3cf877724a61e4c6da8da110b236920ffc0551c6e036c6d340a58482070405284370936021c36385b10d8208bc3958ddd03fd1f0e00085ab2be90906052856d088610dc24d864b0d9e09041b687c31a523d9c6ee93d88f87000471d8eb11bd238846d884f11a9d09060528437093609023b0c64b088a5ba2120c6c70d821cac6ee82410ec11a2e2d8822e8d07015472180e31c6d10deaff80a5010e00041e493e315110296c6a87cf0149057e0008037275a1ddc42d87c31cbe39d4b928ee0814b029400083c90b221a0c04387150d8e16ac2d686c10e564dc421b868b114a3774120941102be1d849a488c31bce02fc3cf8ead1d6237a4703988515d91a0e36386c10e5e1a0c3e7c0a502ca10de24e80870d8e16ac2d686c10e564dc42f78ddd048250449a484c912ae23dcb9888f311d623a438183e5085610da3e2c8f511e20f3c474479f936a0002052c6c70d820294397477980020f247558eaf1b6237341f78eac8ee7000401b8777270e4ddc7218e172daa369a3a1ce3b1c42381c0cc8001079238ec7558db12bda388210dce33043638d2389ce65043639e2052d5e5014916de73285b71cf11bc672a85b71cd5083e7988a04814b160c052820e8dbb3ac475a891d1bd107ae325898f2d3d02969ec86430b5616b4341950903d61da435480a5282107ae2c181ea8d071c542c18e4d000224b4772462d8ee639441118e528983597431644ad8ef2310472243458092010c6e7431d8002101c2048ed68577593c7644005880e0012107c0011dca1024043871500023b9476e8df9000a37020f5c0870e2a000401b83c90b563b949f18e4d1cca37e42048153146623bc545805503d64da20ffc00107924f8cc628a2081e306cc50a40a5a8560ff4043871500020f2477293e31daa37e45768e14810f083c0ff80f10576029415d80f1010e07fc1a2849b2d3a1b7215dc1ff01e2059c0438421068a096601f854c81e3021c078818f0e1e5c4c7598e47031637d2078c1ff068a021c210803f04b20b9c18e80f113c64f7c15d425989820d1424d8086814b5a740c34087895a07fc1a28087007e0962043c6830d8e1b04052872d03fe0d1400083c90c92021c044855b24f63d92043c6430d461c3c6f8886d3176021c7ba89ab0de1021eadb80868de321b4321864b0b5a16c4a8c82132b6e0af47eb86f115c616946a640a5895a0292378c5ad1ad22fbc69f8b65123e35fa256cbaf03fd029634181ff2c0a0d1436684ad0a2e00fc443870f014a156c58140a583fe10941a286c70c861b04b1396a120aa3dd435498c12a42) (ReplayFast.packedGroup 6 0x282c50d816d25f507fe36f97f92e6a2fca0f5cb2707062bba0b1c5ef02c6184c35a8186827704ec54a41d983b229d20c3c187140d00262ac80088397380c462876b039607640f0d43127ce1b8c51941d9952605b455e41cb94ca29a44be8a6e83830e9c5d8416d8caa2324462887f0ed61a54a18907a80470e8463e4009ad4217bc2ad85730ade15c4011800902da184c0b1818f83123bca0b1c6b502c506260a08d4b028505b62ad96a10bde1ad40c3814b14a6298409dc6e10cbe616455889a3152d00262b9856f0ae2008c2c1813b00121bb42e78281072500267d283710aae156cb5080090e161a1c2ed85dd02da061c779814b02be0e3439780f1144a1b540c48ab115422b1454e8a94831352ec3da88c915062abc549882b07e1061e5058a1114322854c0e8a0882db001c1c6815f0e5e1b141da836882bf000439287d6800f00040de8ef3000e1c94081824e80135a8428c8c950bde27acc5f80af004a00841fd813f1de60024c74815f02c728345098a0912fa286a0afcdb90bae06f40e487348277000419e97bc8047155c2ad80230d6a293a011c0012d423e940af861f0c261bb430e85cf07f20a04a2680b501665ef448a807100460084969813b02c5057e1b8815f02da00041b88393067a19943438caf15f632b4a5c88b3249a1d74657416d9f4a5a844f598bf015e0094011802107f604fc4f592af02b6058e0038ef3140d057e68a8d051a1a344c6888d170cb219ac2de414b872a198a08bc67715c902f612b84f4815305f4c0340a79b6e36ba00ec14b00390296343820c810f15a4be4406d88ae256202ac7070a19014e06980bc806b00d430c40518e061762027c2290fc9007610f8e5a8023100c576400f874227e2001c6e513190006775800100c6003c03096d100060002007c3210001000eb98801109260144027804d0b5a3b9470a933b13b63b52000c0a5001e000404380032c8609aa001c0030935000600181d1001e000c0088127010e007417480a52d3662e40088001079216ac99b8de315590076001801d0022049c2b487c2803b0e4c2ad8087001e62e40018011024e007416c8881014a12cca4e82dd04be384403682a5000200dc02a883b028a05840b68053022e029c6d9877680ab0aec2b684431c9a01541209253014d02960018011024e07ac043c00f0022637c03c8ddd31ca000c09392c92bfe295a007c003014a003c00181c10b5600442d686250c861aa4b1280110b56049c0e085b130f209b2007c00f010e000cb0d80a9001e021c001801102be4c74b20415f8c861a9400898b119f24cdc2229801098902a600780870006004432185ab0b5a058c31240878006003c05486910022049c32180870d521184afc969b06ce38443168e710f3e12b404385ef0022000401b85ab0b5a298452f8a5b14b2518c7528e8d1c9a3b9475388bb00aa5564b3093a1271e07b43ff884d066502a600881270b5616b43128086801f003c00886430d4a1202052c011024e021e00886430d4a5852007c00300224f1c0074047824e28ba007c643001e000c00886430b5616b431286a9314a384424d947d008d003e352800e808f07fc00885ad0b56189415d86430d52629411d821906ce1a4400080370f3e39c474698c525c5000e2c88002803b00440c496148007163c001400f802200041e493e3298600442d585ad1aae08fa001c5670b26011c007800324fa258c0c780a92c5e62dc184801c808f156c2608053001e000c18e8583002200041e4864b0d9e16ac2d685b1030e0db43a18047010e395c2bb80a50c4a1a440af987903961dcc74a82251cb1057e0078003030e1304043864b0d9e0db42c18743008e395c05281e102bd029600886430d4602944a681d883c300442d585ad0c4a5ccc4b18f37069a1d1c3ac8a4e82bf3f5c7c140878c961b3c1b685830e86111431c40478022190c32585ab0b5a1aa4143862503c1003e043927d010e3f44001831d0b06004400080370d8e190c36785ab0b5a16c436080530982011c61780ef0436395c2bb82650d464cdc0528777025a04ac5cc80790042097c057815f088613f41e28c3915aa253416d800f07063952132c011319e01e4096421babca021a023c64b0d9e0db400886430b5616b435480470c4a1114c5882832d023f5c10d894d06f63ad210dc0110b5a16ac3128acb16da0de413240878006021ca84870f002216ac2d880a9185e086cc678419054a1b3400885fa843700440f5c6433195072e0f5821b03961efc41184bb0de507ae000803700ba4e1c41f84bb1c8502a600880010c8616ac2d686a90c4a2534c588ee11bee13c454740878006021c02982bb063a0044321864b0b5616b42d881eb185e5c5c12f80a90d4609ccb2992b9266e0b6c3788a371c92062c6fb427380220cfa054c25f00a60aec18e80110c9616ac2d685b10c4a02a445896530b6d07ae023844503d508fe00885ab0b5a356a043c0030c961b3c387836d022e004432185ab0b62021c617823f319602a600898cf00f202a211fc0112ca628b45198a2b05fa28da054c23f00220d0a043c0110c8616ac2d686a9010e189436e80a903c362c41bd40038ab6004400181e104e60ba425698b9063a49f472b8289086601d403c8344869b1b1c321857920da1d9a1a2c57700a6160c09485710042031c7eb8001006e)))) (q (q (ReplayFast.packedGroup 6 0x3a5a084c56f000200149d181870212156c2b88559054a5fa4ae293c9058e2e045a28f8316722dc45898ae70d26196c40442c786ea094a144c3b3051206260c48bfe85775a84a30929b050d0a962b8855b27460a941c78d29059a340a152cb5317022d1459c8b71159e2c4c2158675069d0a261d987b117fe577c4e74109830e00140848b270002156c2ac97e90ae2093e00083b506d21b140af87d7131e0e92084c1090009061e00080050ab6156416382892fd20dd4127825316762b645788b0d165a2cbc1cf8186849f197cae293a30dbe1d0445c88b31036493412982bb071a0ecc8f7933d049d094e1c683b30f62094a144c55b0ae20b1c9d1862907220b2c2f782a505122bc45648b0d165a0f3459942a58ab60b2c30a85ef0e6e4e8c15282db124a0dca16dcd1d1a5e34ac5d08c1f1926345c26f870306fd0a962ad82cb0c2a17bc9d186df0ae2197c3a088bb116621ec9269275054a0b6c1d08e0485b74c4c641959118250b361d88f3104a50b2e39986ab2bca0b2a152cba5054a333a165d7651005094e129927d19190b1e00085590ae2155c2ad810904a25fa495a95c5000d0aee57a8b5516e62d7c08f83cf09f10a965f28d6f114e361a003c001112e0ed41b4836b0d8a1b2c0af97a50e5656dc4c795490d3a032c00341098ab600041c9827b170604240af8803131e5daa144cb19162e0fac58f8ac7085622ec41582cc84f7191c49986d084d719a4a808c00849f2b841cf8c82843749f457b8ef283ff00040b2940282132e0c084940702bd05b69858a24828b4a6c06bc00101d20b2a042d46d1d2d004e600821b1166493499592fb0e022c02002c14503fe035c0a28005002633e408c8cfd0afa33ec12788b91036332427b8cd4802749f408c855b0ade15c400981b3010a358c0b697fa810b1d5467c948b0109004e67c8b79169e2cd45ac826b286100160a280d7000a004a135c8b3249a22e440d84f727d22cf2120cb5b27d22d0a009d27d0ab615cc2b785710026090459d8b7f16be2d1c13d8b5484bb29ac8368352802719a400942418482414a009d27d025a04acaf28071004202bc06389b704ba36ac6d48dcb1de60b1438b8b7d04d6004a141cb2329ee093e66494311951051600280d7121204b206bc0d7028a07fe52e85730ae215bc12781ff15862a8453b8a95150a09ee29584a3247507fe132866902c64bb4462876b03fe2b045498a9f1afa2912042c6f518aa02142a294a91921051606b814519f2156c2b9856f0ae2002435a8b7b16f22d041b8888e828b00142ad814484e71b8452941f983f222cc926931b14a1035e00280d684373004459924d25f652fc62740d78ae615bc2b880d7043603c450a8abf14e22af45478a4b15361b8432f83a11345093e5058a1914362804370816328c9086e06b855b0e6656dc12782410435093e50489ff141a286450d93e90fba017a120cef320da411a10dd5b720a505162dc86b51f4a3c6a06bc55b1b0a00042ac855b0d6a3c6c1b88fa5072616e46c5833d03662de45a78b35185a19945bd8b590cbe61c2002c00501ae05120ebc2c7171d072e57f8b90828b17bc2b9856f039615c42b785730ab617bc0a2416d9ae633e20a2d27d025a04ac0388021015e031c77981451b56086c106824f26550516779824081af00142b785730ae2035c2ad927d0bde04b409580710042031c7798a09141a281c5058a15143619d40b693e881af156c06b812d025601c401080af071a095206bc5710ae615bc2c1812d025601e4038802900420fcc063812d00e204ac01080af02120514af285590ab61c5493e8369076a035c09cc00103ad035e0008da91de6035c6ea89d704e617042ef813884e726cc6d4825d13ae099c18a885b0392509a002c56f000909b6979979884d72cdc2518b4283ff60e437086d71521072e2b881cb04d6099409d81ff0ead09ae67c8a71157a2a3c4fb8a9a84cb1bd4a83424f918e231440d876b12ca2bcc5ae8b7d11a62d4a120cb7f16762e045af89f716a9086e67c8b5916f22d3c4fb8b34841b1bd437f8b5a831f2cec2518b4680133c6cb50818e800b001400441d9964a14ac58d40098bde160c2ad85730ae200240e5813b041a083c3ae81d9076213ac87a913b240e40f490986530e3a585a106c0f1027608340ff8a0927d228320e5cac3158a2a8453b89f7152900262ad8f1b2d420cfc39a81891de61422002c0090009058e50283a71479040e5a284a3167100162ad85830ae615bc2b8810310061c542f7816303961c5410d8c6707623cc47a99213241e481c002903c847f1e0c3ab421b81e2298c106c13b03fe4a1451e41ff918a1dac0ec81f9b072017c3708a32839740cc8fe912f21d6585c8f9418785de4a0209dc6690cea2a02081c1030275057e362893a8277156c78d83710bde0e341c9825101e204ec37685cf04f6057a09dc0011e3604ec1ca836f030e08fa09dc13b03fe19a40ec983a827704ec657415f8002156c78d82510ab217bc95a82850cca057c1b7820d030f1b14365928d2aed057e11d86650bde0e540af8613039632bc5628a8515422ae45238a950cbe0c6c3a2415f83f2061c0138143076a0adc779413b82762b12081c0010aae1c94390815f0206086a11fcf1b208e061a10dc00107260e342ac85ef256a1994106c55b1e36411c0788a07141a) (ReplayFast.packedGroup 6 0x19400f963f139600ea2ecd7ff099215942d185490a8e08244df846f08d603bc4a882372e460f7401295d88baf0e7c4f345d5a522077496997b08b9f1a3434392cc8b8719cc10287d88b830cac4ea45bd8e5e1ccc36a892e8a0b1214b80410b8216270a1f8d28d07e113fe28284ff215d14069198501215116de23d883530950d3e386834e8b630ed41b545af8976168a049d4610126033220fd43b0ad6132419786ef06925d8c355867b2d8a107c012862b00e64a521b3d43b25ee15ac19786ef06ce0d222d6c5a90e061fa445345ab8dae56f22a6c7f70a990cee58b8ad715f22c8458d833b165116762c784ba8aef277417f93cd26c5153637d94cc8a8b0dfc39740938126040a25dc56709751436177811f2c1113d61bc83b489d72f0435a44e989be1732262c70314450f1615b83c48983175442b44bb8b220012000c001255510e6000843888b3000422c42158002085200dc001003512ce000955e895b00044bd433180020cc208dc0010235128e00084e8820f0004083449b80025f6a19ec0010679124e00089fc89070004a3344818002245213ac00104e911860008d1e88af00043e4445380024c9a222c001262910f600090a6886f0004a56443380023cb2218c00112fd10660008c6287e30004abb43eb800226ea1e6c001128502c600080b0878b00044d243a5800226f2153c001054d0e16000897486ff00043eb437b80021c6a1bcc00128e109c6000827086e70004218436d80025daa1b3c00130e90d3e000979a869b0004456434580024c3a1a1c0012f490cce00097ee86430004ad1431d80025f8a18dc0012ae10c5600097968613000495142ff80025fa217ec00111150b36000968a858f00042414289800259fa141c0012d250456000811484f70004ae74265800255d2131c0012ae5093e00094b0841b0004ab44203800255ea0fcc0012ab5063e000953883130004793410b8002042a09dc0012569025600080948207000432740f180021b4a037c6532ee501561d18c5a800b15940024051823e40d2004c399248900162b98004800f10ac46784a3104e20bc23d40058ade0014003800900aa298c13283c90ae2014403789dd041e0e3c69480f123fa2a7c560852b152501be398806f153e2b045498a83123252949bc406f84ca01bc36b871d29b6080c32f88c715fa29a2037ca73149a28a432f806f146d014609d80510ead015600280070012298cb5a83c90ae2083c08186d900aa2a7c5498a191506063c55b4055ad6a0f2410781030db2295452d8a5114a60f944959313118e015451e410382761d74028c8c9118a20ac3b58051020629d454188cf1579040e081957e80a3299c54788cf14f100262b7800900a2001c2b88189153e2b045498a831432137c295867504c506262b88265059a294a028c00714c5002600280070ade00242b8855b00a20624530418fa6f2231c42889f314890626b5a86d902c61e0c07889dd049e28945068a1314020cec50440f1858e03c2028c55b15422a545628a1b150a01442dd824f04f5002600280070011040e329865f14e103c613994a6801315bc1e4857101e2040c0c48a75153e0024541418982c607e2081c0f1152a2b1453b8a85119e20ac45d94308013002497d40078ae6001a009d6a10311002696d88ce800f00142ad800705d23612003c2fd001200141e4800703d615bc2b8855902060a2410640078002156c17e82510012001400989dd2b8a15bc2ab85710ab2001c95a410396762e045af8b5515ea197c5a5401385d215bc2b881eb1e46063c009810316f1004e0098282831f063c5bd42fd8ab600141748f1b016602d40128aa6801300142b7855b00120ba6095812d00520ba2127c9dd049d0ba603c83d885070a0c62a42db874e5722084c1a3211d02e600085c2800b15cc2b7810901720012166ca4f2862515c52840b994c6156c2b880b914c1098e21e8a4481731ce405c86f50dae080c13194310e7e29a453286333012137c29588c705fe28c2131c8b911662144926973d14f6282426f852b22a623e4880420394ce29e4c0487dd27cd02e652f93a314da294c370816301722f4c52040b982c61b844d14051956229dc4808a4700a2571455c405182621c1c1e785a70856197c39b86e109be19c41f289f300a2214c4278203274220ac41a88e110861b9c9a392a708a602e427c946f04c617d40a98ba28597297c524954514790b1e330865f143d0aee0b1875a854b4a14522424193ba0ed2084c56f021108365be8b512a160902084c005021208320ecc1d91631094e5638385164d0836000855b0ae215641298b29041a5fa459281eb05120ecc1658b5d0d26602c5a9428980024ad433282fd164d083605f820d05122c9c4478b1685132df45668b4316a2198431b425380020a9416397e904a60dc415d8288858f0e3c69482cd1a02333c66d8c8b0a56606a152c00105b65fa495a86650cf60b1c1528371076a2e7a152c2a505fa1bd45e78cd9199a0ba460c42fdade6223c59542a599fe2f3466b8cab19960ea415292e4858f340c59f82fd199e32bc66d82c718350bf65fc8d671a8e366c6988d751b2e1d2405d842b07ca1f2c45d42db80025fbc16d42e9a97a529446942db876a1b44a308bff24fa0022165c88f167a2b6c78e8b0e858f047c53e8748854b1f743a44187a632)) (q (ReplayFast.packedGroup 6 0x10ac32a882b10fe1144ac9982b08d5098639c85a7085619ac32a8649105621fc22a828f08a211ac1c3826114390a3e3258a1d085619ac41a887f0c4e0a3c512464b8caa192c51e8701261a13fc4648261105649ca325c8db0c932324321d30d147918a63148a52835f05ac2cb81ae847f19a411f458d984e12bc32a866910be222445985870b1a1a6434a94310822055c06f822b29b119062cf84ba800b2ebcb0580048c735ddcba7463781f2294a319c1ed171d179625587ce8907186c3534433890610cc354456b8dae14bca224347b06a4ee207ccd5f068e03e41a383b1067e15ac5838fef023e326c2668f3125de231461a9259204656444d64347868e332ca698c170d8a5f441da831b0dde1ce464d8c57197633b4c0482ed118e30c426f9197024d0d1ea6986c52fa20e54377838704a21bd42f287d1118e3314428884518a62c7c1a394e70db615bc6694279b0ca58fc1ee97590b45063e13c818e8c5b49f45d7812d0256149403c941487a711cc1e98820830b42fc0c290048c53169c1e7882d0c81189e43f882b0caa114434c809b058a52d2219c0eb086518967ec94fb027a50146f9410f8d0211fc460810f07110f9e9d898a10097012c1f346218096258230fc04b0e31082602582088c33012cb6545fb80961ff22fac04b0cb91776025895c8b8f012c2e345d98096256a2e1c04b1009123e025848e812f012c04b45c1809625522dbc04b129d1646025889083a7012c0e945658096252a29ec04b128d00b6025802c80fb012c03e44eb8716049a031c04b12a5018627587a6809b2acc6cc8359039d012e025806300c20732025c53d0ab62434025804d040114f6025804d1de62432280c67d020513fe334907e89b713fc280413982720ed225bc47509b50dce340837288df197c9fb957e88d719acbd944618e125352217c5f100ad0df61be93012b150cae6068c4f0656335a1e9d85310710f06374978886eb0dd40778a60861319f418440ef86ea03bc1e043cd8cea02ec2db43c186ea28ba1bbcf552a921caa1b9c9dd16ae0bfc16c92d705ae108c41b43678b2616721b1c15501be265a1a4c67b06cd0d1e6768c110656314a197c229045a1a5a189c42f22750b7689d8b8b21e90ace8888fb50336435213ac96906a5099e5178a3d0b82297a132c333076909661718066837f51d4a7e871104c9056e2be81e4821f5f342ac88a481cb1ebc1a340358b060eec01b8049044e0174412880f07a612bc25080352d5a1c5427e82e4817b098c12a406780ce056c88e4067817a019c8e4817101ca2ebc7fe40abac62006c010974c80cf03940da91cd00ce156c4eb4067a39a149c033810f0156436c7fe818124fa46d48458127037e47145da84fd0a06470c29382592bca1cca12cc559042e2e6c21e42178bb61254aa441bfac62006c0108423280e1cca0dec7930f76375a0d7c2590aa90676246837282f700fc2aa415b821e07420a7c22d153104960869474821f4734087858f2391043e08791cd0a4e12ea088c02507863d92087c59323990416242944681df0ddc52440e5940a019e8e68067036a156c74c40c5aa4e00acb884067836a019c93e91cd0ab606f2033c067017b436c055c55b2399019e5f480c50a42470c29184fd017a066c0ce8fbd2372505c077806703363ef48e48403009204648e680ab037e16140828d928157472420191cd01fe0464055967301ca041643880c7238903be8d88219042e08b413381dd04260acc8e785dd28690396070803331d5031e246859108360dca062c143017b2fa48e480ab036a00a401080fb020a04340de90db033606747de91b9017a031c24c848d092e47148e1858500920394adb81412042472403c8071018a0acc15882172d06239443840e5a392103423a8105204203ec01484fd0a4615d4b3982651a7221c467184b70dda4d0a063c10d21b6066c7de81b5020a06f48108111021e03ec010802917d24724063807500e203ac8e28585081a050427e85232ce6473443884bb07ba081c23940bd819e0384063848d238902ae0a4814f2116019e93e9020803758c4b128ebf00362baa032c0fd2a6e0c1c092403da59660ca017c7050b85007e00f84c9005e1c7c01e85650b4500f6032801f0ae600bc364870d0c361324ae28067036a098c264843530ca15c42b2863f2d8a05c4b7c802900565bec4ee80ab02b60f3433283b5007a0cea033c06501da24e2017c56f0aca1324ae288a1005e09d4473402f899200bc2d1801f0c3610d4c328067078218fa033c4c90ae600bc21a80652b8a168c00f96f913ba02ac033833a81571a742304067865e199426495c5003e00bc2d180652df22774c1181710ae6098c0da83b5007b00f427d8bd10f6e2f1201ecc5b18962ec44ef81ae805f15cc032801f0c42188c30d84c92b8a5c142a085490e461ca414180e5086a61942b885652d8a0f0401795d10ac60094014802b040602ac077969d022605ec0ad9879017a0d8c19d80bf062600f45fe8bb118ea2672032c01f0c3615941a44005800a168a00fc5d92ffe13244df856508de03bc23586a30d02007c032972300ce0b744a88dc50e65019eb9383dd004a5ada032c0ef0a79007ebff84c9137e1594237846b00ce007c032972307b90196031806500ce272a2ecd7ff099226fc2b2846f08d6168c2a485470bb2) (q (ReplayFast.packedGroup 6 0x2d220aad03323fa100c27e920102aa5fb4234817f910612ec2394155ace603fc2ad90ea829b145c068912f029a492ca0c90eb140a066ca0b8fc900425b620a6c0d10a2e03660bf920081a7038406c80d323f23d444c88fc881a349f41fa86b4816349f435a40a18452055406f903b03924b3c2c18715024d014e20681e32a4647e201ccfc9225e475403380530336262c875803923320a4c08692c323fa00c47e48519045244bc0aa80df2612367403c807123ee100c0d4938f0d62160c9258691096d00e608692c323fa44bc0338081013600c411480df261236748fb892103521e142c1924b2de20284221825f0072261ca0792ba80a7020404d806702aa037c0e280530f760a34149937723320284a98803880bb4a1c2b6404f8812104420181e323e6480c8fb8463082612142828829301a134a00ac14d0a0647cc90184050062011402791b5002a0f5428f8813101e20741f484e50ba2174c2fe8475233202c402e4015808a480c8f98503029a013c8da8527080a00c41f180d1103a215429d8d230c0e1dd406c8015225d034602791b5080a00c41f484e50ba2174c2f985f708ea4664a6c80b1aa7603447e4404f880a00c406d822b0eee1dd4a6c8815103a0f542f983e8802b149c2c884272a22167c900400b823247540aa915d023e002c8f780150f361ee46dd92c1019e038406f80d31ea247e48da8fc904fa022415682a10161002e1468155009e466418c821f00161ef46dd80df01a646d40fb8fc8809f0a34aed82a304be013a118c1dd2bb654c4963825f051a013e0278066831b475410f8229045a46648da818d2405087602485192cca47da105d12f033228120f8c68105121a920f1c403081247dc1de91f2838f3a14a9241b987760ffc1e841a98092100c1b1417b835216840b5817a836f08dc2db41a988421684552418daa4e00a415341858b26295a0c0c3bd2d9257bc2f081e327b6040a0bfc4bb14ad02b611885b680ef10742fd971113a608ec0ef8619050d010e176884110961dfc3fa8317038d004e0e8817f08e61c5458e8a57217e06e40db818d24fa3fd44e789ed030200cc1318c8d1f26010c0c28be9002656dc0a08143110a10d4234807700e2009c01090ed087a02b4278840925a6435410e9368831b295c58e90bf036e06e438a8bff20b6098c78f89cf0062063487195e509ba07c40d483fd033a2ebc1a9840d113507c61148225043e33cc864931f219d06a602292cf0262216c5d7889a82ff2c740e88a570352273c93e817f2275035eb8e848d01ad05fe0cc817f1e1d06a658e8a5702e6074458e82630352295c5ff8181030a60f4adb814102863234009807700e2009c01080ad253210d421e82b30c8e4b4c1b782b91772301425489ae835349f4b1a8bfe830b2c742be81e114ae074423981f1163a2ffc28b88850a4627b40c281a903ea330c2b684f108d244c20c2cb1d14ae06140be819b1edd061652b8b1d03a227b423981f117fe145c44285231fea06140fac6eb0a890616661856d09e211a48764181830a06040c58ff483e3074452b89cf0afa2c740f0cce7074e314208bc63b19c902de7f08a5c814b02945308a51016e045c0f086f50cd61d5a0f0c8c50ed6078208bca5f014a281410580b7022e2a4c47688ef03e20b6c51f41f189fa49342c6856f1985045e0528a6114a2029405b811703e21bb410585410856371c0fa41f194c2607452c4117847e294405b80a50856371c08b81f1155e10bc55b41f18dc2607455486fd0a6d045e05b8a050e2a29446e386550b66092ca1881f1117622cc45e85ef105620d4926876f2e1251a41e481168497029411f8a51016e371c32a8a57156e179499e85ef119220acb8483c91b1508fe05b820b0e1a28140528a511b8e10ac33583cd144a1a1c19c88bb119250c415240b7816e298a105ca0514a202dc052842b1b8e298c1e68a25047e082c54f423f9b8e294405b8a63085619ac11f88c9118a20d443f876b08f201bca1883e30bde2cc4501420b88564fa4aca83cd11922adc5218a2483eb1c3433581f5106a21fc23c806f07c617bc14741f59176232445f40b7814a110c05b83670ad907c632a826d2861045e6718d8b154502de6e384430d2215cc269923c814b29446e380a5016e045c52c857314ae10ac335844b10ca294cc298586814b092c52f80a514a207c41b3877b03e907c6052928714ae29440f88a8b06822ac20f8c6b703e22a5447e8888814b029452880b70dde07d652c811790d2294a052c0a5016f092c52f40a58496371c2218691014a134c05b800d2476614c52940a586ce029205bca570a660b9491d40a59b8e29441258371014a110c348857309a6295c6e881d12f71029652f8a630dea10ac33586552e7a13fc46482c5022e20ac41a887f051a11ec23c826f2ee602dc1f18a590bde17e430492eb0616296c04085eb014a569c105825f03e9092e375824b0e99045e7f08a250ea6045c524428faef60986271837f0a49092e125836714ad092e528842b0cd6371c1258a5904c2298c225864884c3160c375874f1ba211842f7861314b662542be8a548497160c3758a5104961d3c6e884610bde50a4529424b94a210ac3358dc714c609845248455048e09241258451051e0d2c4e044558e721954314445194c610ac32a8a49022e091c1258649051f) (ReplayFast.packedGroup 6 0x13541dc84430605006e005801b0072492a00ec00b23fa014c00b909900ee00d428191f70096012400e803980a640ccb7289710071006e02980612e42166420a801a8097002c8fe80172132140c8fb84fd081a1024027404980ee00d427e800b002e016c7e491fd2132140c8fb804900a640cc0a38033008a012c8ea806522e601e40d290eb2dba2b74b5d96f90ed2110c13b806711424acc114944726d247cc6918d6107725cfa03cc0532066005c84c8147006a01247e4807709fa002c02d804b23aa01948b991fd0a0647dc0198045163a0d9c2cc8d5115ba03b4b5d96f90ed209dc03388a1256608a44e2944726d24664088976303f2348a02dc053002e262c3d3859d1639012e0418076806b01dc00591fd002e4264029903301fa012c02d80790432025c35e80352dc6262a01ac053006a098c073809d15b9025e02d80770096002c8fe80172132014c81980fd2402025c14c836730a5025e00b8083006a262a041c053206648042c998010ab600e203cc0770096002c8fe80172132014c81981470066011403c405b80ee012c00591fd002e42640299033028e00cc022805b00f3178c42d808330a5016e8ea800b23fa005c84c80532066051c0a691f32fda14e442a88570f361e4c28783272add012e00591fd002e4264029903301fa051c02d840d0812104420181e323f247cc90191f700c2012c8ea8079026e1e8c3ce88010f26025c8ae85110a6a0cda04bd6891bb6118c56e4079802e426418c8181233101de900818500160362027c09723f1012600591fd002e426428191f709fa014cbf6852b01060124671400b809e002a02cd6dd240100d6029801d84c613ba005c0172132002c0e8912f03320162005c00b23f2005c84c80532066007403a807900f60ff420e8417084a47dc90080ab112a13f41728077263a002c029912f0152480c8fb91f323f2005c84c80532066051c0198045015a46642ea9173044e00d431740ad806601141108f048157480c8fc80172132014c819814700661e8403b8dbf05a2053c8cc917323aa077407240a98ab61ad203bc0e12cf244ba00ec00b23f2005c84c8053206603f40a38033008a02a40b58aa50aaa13f438a81350f461e8440080ab23aa01dc00e9199015a019c0718229265a1004b6991f68157005c84c80532066051c01980450b221ca4033920301c6103c2ff4077802e42640299033028e00cc02291d522ba06dc03380e304524cb4b75840f23e601dc90140a98152016602c90ea815344bc029903302fa002c8fc80e1002e426407e8147015213f485e8134815344bc029903302fa002c8fc80e1002e426417387a5002e42648978053206605f48fc80e123aa32648f78319233202a4118915c80171084005801b21d6005c84c98690415006e87580532066006c6a8400bb0d2002c27e80172132014c81980fd028e02ac09a879b0f7244bc068989f1ea10346b8992008157005cb90898a8017014c0559869001502aeac68060801744bc0699721002e262c210909900a640cc07e814705ce36ecb3391d5002e4264029903301fa4b146dd915d00161ee43cd8d2d063224da051c1bd0245014eb058052812f04148f9405380a6020e1b3920080a701648758053175e47f489780172132480452b924b01563d4404184fd0a0647dc242841507e600a4095408383320524041817480a7014c02cc55b2401014e5d790eb04aa480425d80ab225e480425d8017213206649258b1c809f163c9004049a88e3514927951f2bba1a1201cd08d21d5006e00d908c802f2fa401c801700923d4406e93a723f1005e00b8f51009300e40689200802f01648ea91fd02b2049406b90eb0072057400b91f70a42014ca9a95df005203ec819952323f201240e3844923e608740a6964c809300c48ea91fd02b25fb410e9665029a5ad47e4877708865c5200bc12521d6020c018805923aa47f40ac80d700720124201804f12424cb43be87850f2e2174b2280a304be110c04b927d20665fb400b920122e6164ca8788792bb6614c90185b32332174c305409780b247548fe8159080600c4024804f265a1e5c09290eb2a4a49f4819404f824a43ac04180d700b2475401c815d045208b493e814d236a480c027809723f10496092803881af00e493e903321d6354484680d181da246a02cc03910ea01cc950404fa3e65fb43c4403980b256dc0ab805926320164aef912f02aa160c5f4924b23fa480402780d121d6066c7e4899101ae3d44471803882af0344502415597d2034406c414da3aa08940c64059a25e034c06884fd0a2e148429191fd23ee055c024840324fa40cc019814d23aa05547a881a906c646d490081b902fe01642f1417f82fe5fb20c6c18d22e506e681991fd0806110c0dc97ed08c611748fc83ef1f920a241bd41b982ae130429c41a9a3fa100c024912f02ae160c92592010072035c0d48fc90886118cb7891f32fda1e1440b81b8807344bc8fe920124964754819815700ce00e41148977018e5c843cb97ed2a4a43aa0d4d1d5206600cc8fe882901ee480c691822d0efa536442e97ed2fa6310c2d986910c1d05560a691d524fa40cc019851723fa14848fb8403009244bc0ab852309fa034c06881550b06492c4c892011f92119cb8990eb01fe066c81d91b51052480c691971b27161e3cbf694cf08ea))))) (q (q (q (ReplayFast.packedGroup 6 0x57cc12f9215052a0b3c02587df0f160304114904f247a054424f8ebc81d30d9c7ee40e580ce14647ad8ef71e160544019822903a20d9c2cb8add1ebe0e4caf9840d04be3d4c14a8ebc81c707441b38d9481c324f4096975b2dde123c0e880e106ce2b72070d74f002a5d6c0e896ef039a123c07396d704860e341c982510e665c0cb6e80e1069a1cbc14285df01c60ed448240e3871a0e4c12880e703a227c415e95f30c8a18fa070c39301ea039cbad86bf0dda0abc07089f12be63652070c883076a48546388afb195d037e00895290d5503762b896fc81b7407c80d82931ee102a66108c5d1a6634d46438d3680ff2ad449a8cf880eb0294527404b81b60a543f097ea806f50ec36180a9285a49ac26596fb01a201d41ee40178b262294008804b000a007c2b78573114a057cb81888329fa01fc2b180370a2a11041d8814501e602bc0d3801680ff5aec036d80318e2327a025c0110e661c2435f861b02be164c452801f0096327cacc859300da037401b406d86ea3c0c005404b80221ccc30d801f2b32164c4528005300500de29e836904820e4a00bcd95140900464c792a12bca007c2b785af09a2133c26184bb002e185431187250e421a6c350954931de0db40089721022a025416f81cf304613ec5128c3b13de144c2818ade802316bc26880170d36007c1b684cf0976579430d97d30c4663bc30a84c30ade55244528715156600442b293d714fd00461c980bf206247ec84b91f5310a004200bc5af09a2133caf28017047a038434f98ef00da00dc2d784bb003e1a7c5b084c30ade133c1fc88a50e2a012c0fe8393017e01fa025c5af09a21a7c00f836d16ae012c1288000809712ec4528715071a0eb46cc85730e8e012a03fd17123fe47ec84b91f123ea62147334037abca16bc26884cf0976005c11e98ef0d3e00dc00f812f06da1f0201bc5af0986051200bc5af097657942b780e32e4256dc00e98a1304a00dc2d7801f0e2a160c258904f01be454488d915520e608ac07e8447227e01fc0d881f1002d037e920801f0e2a160c88180ff2c2e039485891cb2452037cb5a938d0a0648d2072c41101ca422480191bd05325ad428191c081cb08ac06f807f2455038eaf284bb006e03940714037803e1c540198037032a40fcb5a86d881cb15bcadb40e38976490c25d80e30456089c11091630f32460a071c4bb01d212c42d7801f0ade1c542c1869101c63d5c03f80e52e52174430684110816489a074c0451da1039625d8f5709621c542c18eff05ea4904c01936880ff1a44b5a807f1dfe16cc418932481c712c48a88e9322363ea420880d510b64da433c96b516c5038636c83af0ade133c26183f3053a0f0c13d40ddad7631c206cc7390e022354942406d807608e49d196a30b7601b413d82711775016e39e838d00b6002a06bd717083d034e89b906b0a0644ca056c7090a1501d603a84c7252a009405682cc81a35e0c21a9780815302a483780a917ce0342056d42d05aa02b2054cbe702665bdcba8807500e202b42b78550810f025c64f8c35010e5f8404b8c9f114a049c2b9874d0d8649ac0549751099218dc66440a9812e327c3a686c324d6022404388a5024e15bc3a8942d015a61947ca963f252a0e1cbc14087812e327c45281270e9a1b0c9358751285a02a404380ed2a3a4f7cb7c93032df609e204bc443012e034cb5d80ed015e023470940d381a6455a056c5a3024d02ae1e783cb2895025e04b8751070e2294221942d015a5e0c1ef81270156035cbf040ad81ae110ca1680ad1565035e221960b01ad034e22181b501a6035eafe812d025601c44e840d3afbe06d4452844301a6049c06b85a281a72294221942d2f2a034c23981bb22be4ff458f40d7836a1e4480040d38886229406995210ade3e52069c1b52001025e2218097036a034c04b81b52fc2025c0da8da281a7531c068cb9920010276a1688a5013902de5d785a2815b0744bad83e1015502a62cc8126812f455c054809f088650b4bad83e1012d02ae2cc8c708153110c11a9156814701d403980f501e6269a04ed72b2eca02d461b86ab00ea01cc4b94097972a4ff45c7408385c602dc033407fab325f4c3554079819619fc0c4407789ce0f1a032c73b1131001e335800680bb0e6c4c940538932014a02dc73d01dd01662cd864080a703a4218404f9d2e2812025d2092422427c81c920509e20042024d45f092500e630e8732803b098c00e4035878a5c7200ecd951bf641ba00dc70d007e1cba00bc2c72c4100564c781cc8017002c02c80d3225d002e005801d0b0600d400a801d0b06005c84c8053206603f40a3801b007244bc4c58061014500e6b6f801c8037127400591fd00a640ccbf684f12402118c02e89c6802b00742c1800b003647dc00a803583a2492a00ac00b23fa005c84c858300a61234a8c819d1ea2106c21197ed0029006e00e85830016014c81980172132125c00d8035007244bc925972101d6105426a920121d6118c0cc97ed1ad500e600e84970b06039cb728971205e59bc7a894fb21d6024401c8415033900e68fc80390b9e040a01cc00b002e42640299033028e47ccbf68449038d00d600d84970b06002c8fe80172132014c81980fd028e13f4294966523e6048c3cb8787103200d48fc924b2dca40bc7a8807f2d6100d607584152dce) (ReplayFast.packedGroup 6 0x5f24bc0835902ee126c2cc802b006e07ec5178a051d2e020c09f98870d0e27ac03f8dac81a303e42b384351c2615bc452947301a2048eba896f72df23e542d740f98ace10d4709883d06e215bc452947317ce5bec068827f067a19940918125145e03e460a41258086049407c8ceb190a33542d38110824b292452a820f0c7a0442091d86709925f6201bc567114a10d401b8e130b325d6cb7c8fde822b159c4528d5e81af159c3a686c304865f2c06b97ae82231bfc26f86e928450426232893081c734a407141058c8e0844a9d828482034c640b740ff9db2067c08440fd80b22f7a02ac3a900a903ee0e08bd081eb200c233878081e705cc28640ef916a5152073c269143903969e680eb066601e2031c06301e1038e1c7800a817b02f477940e18bba1aaa050c14b05b9016e93e900080872c6402d8b1500862c9c0708b21014215fc07140a181820284040805b162a2c6458b80e50b8e2c7ca1f857d163503960708b2100862c9c02d8b151632038e59498812861038606080a10102010c593805b162a2c6436c96b527462c7c1e780e108de2c5a070c0a10182016c36c96b527462c7c30a80811632010c5938b15298a184458d40c18102010c593805b162a2c6459193b9117620ac06085291636038458f87eb309d038607080a116320204060852916361c3429386ed0c261caa070c0a116320204060852916361c342938043164e2c8c9dc88bb10fe016c58a8b21130617bc2858f6a81832c640218b2701022c8c9dc88bd0ede016c58a84af0b0d02060218b2716321b8458e80e101ce020406040e1963a03d458e80e50ade2c6c0738b290dfe038458f805b16322c54071867b0e1618544238527019d038e58e856f01ce11d4071833a81cf15cc58e40e580b62c5458c80e1163e010c5938b2301ca607458b40e581c62b5c591866d00b62c5458c80e1163e0f3c58e8043164e1b8448589070af22ca4a1884a730b261ec45d88b9116617bc30086031ed620ac43f881b249a53142388b1b09be1bfcba184f911fe4bbc29681db02020c041cf82f681c7016c58a8b1901c22c7c1e78043164e1b8439b8aef061a2b1c0728b2301c62c5ca189859117217bc7b594c515f213a458d40e5849a1a0454684290205038e02d8b151632038458f8043164e607459140e1963a010c57780a1140a07ac57c82ed00b62c540218b27286622e43f78b19023e1b8439b831103d2172459083c1018315bc58d40a180b62c640218b27162a1b849f388b90fde2c945778a05306e2be200ac1690029010e0218b1d00b6039c58a40438b060744502805b162a049c37580430e120d0c04b855b0afe2c5c07084a10569010e5028583024e1bac58c8aef023e2ca40218b1b0e1a0d0c05040438e72160c0938aef023e1ba426f89fb07b62c8c420847f0f9a49341b88b21262616a40218af88143160c02d8b150af62c5c07084a109a6412202dc0ef01f6016a02ec8a5024d016e0778b1d01e62ca45938b190dc210d402d8b170af62c6c26f852901821bfc25f80e301ca13cc42883c90a0e5f541f182633061016e0778b1d01e62ca4593805b1632281402e82fd014207aca5c40a18cea2c9c370890b120e22ec45c88b310fe1fbc926933d0eae2c8435c87010cf62c8c57781eb0ca612acbab846b11b2265429880a080bb03cc5028b290cea2c9c563825300ba152a079c43500b603bc58e8b190afe2c5c0798b270afa2c6c5a68b230cfa04ec5778ac724be22e440d83db140903ce07780fa80bb1c0457c405b96322c2c02d805d01e62c9c59180fd1f460e2c2e38395163e196429f8aee81e756e47d1405d9632017459386e116522c2c7c1944f15f101762b488a50999016e0778b1d163203cc594805b16364bec463881b140a0f6c577405b80ba016c593405d961603cc59485690ea20afc1b8817100ba2be207ec24704922b1c18e8ad681e72c64077857d01e603ee50295b9024d03ce58e8b1b0a52079459386e1277222e440d91b3023203cc3568a0503a20e3c8fd855b05e503ce5938b4d162e194c585831b15ae28141be8af881df03bc2b98b2881df15bc07980ef01eb15c458b40f38ade2c6c3aa8b19164e1b84079801f010103ce593875516321b842b780c1163503be58d8b1909be5c1459281d901de2c8c68d9821163e231c37788a281df5c14592943b0dde2c7c45b83491641038607080e78ace039a070cb1716322c740778b290afa2c6ca1f8b1f0b8e0382077cb17163a12842158b190eaa0d042c08b250e1a11fc37587cd007e006c1308b210e560f8c37e8a1681d3137c44e83e50a5220ca073c0971409039645c88c728a5020604080e1824e2812040cb29164e1bfc0408b250a562c7c32c985b28c616ac58a88b91c1e206c591986b123102060608b290dfe2c9c0708b2501c62c6427b808115dd038e420881b249a22e4a2940e189fa186c9d1896f019e0f24a238b170a4e1b6458c8b2128de528451d40cf80221cca060cb29164e13b45914081823e2812018d74f2eb60744b7781cd091e0384018808106ce03d4bad8fdf285a025c3c6902d1951020601880e1039a03d4bad96ef03a25d3c28a86ab27620cd4a39862a806304b40e6975b2dde123c00a974f03a200c4025c36723d500c6071806701ce146407a80cf03a203940748367010200c41148add0726)) (q (ReplayFast.packedGroup 6 0xd3403885690af6050c01080af2bbe00040e880031e3628ba023c003008d00f623f803b800600040234039aa2612b201bc003000201745174029872e0bc412487710ff60a6c973831f0646035411482d280471c8c141400f9d2e50148234003806e0004001807e800f075c6644003811a00040018043001e4a1ca168371000e008c6738c81184a1ce4177817307420d4440387ef11b20c9444980a719be0f046684023801e50b437593dd0002001c00181d1008602340dd80231916333c0b9811f0ab600ea011c00f000e4a1c1b88003008600a40118c7d2b22021c9a787cd119a219a014c003008606ec0078007250e0dc4046811f00520e84079402980020744807800103a2010c375927d021657945d7812b0e1a1c2c01c83b1005231fc1fb8f3101a500ee7f68baf05d204b40e193a3130d001e3758003001e571c00081d127ba1fb405980071986457c5ed8f34800f1bac00795c727ba00ec001800103a2010c08f803d000e015c5c9403d823e1bac9ee80010086015c65140078006047c375800f2b8e4f74a16803b0fda02cc01e92870002010c046809f012e026c1e480070ab6156467081e104ca004a003c00103a23bec021855b1df20784009819b06ae0ed400383151969026e6cf86eb00024e8c9fa88ab19c2405c334834f19a2137c06c8c50812f571c37593dd0fda02cc00081d103763cd201ec00103a2010c0468ce7319a2e749ee8caf199e1fb404f811f01663bec01dc2e90256009cba4400f80061bac046847f06e2003cae3803b19de2e749ee81ed0eda32ba01dc003007a003c01d847f06e21f3404b8003001e571c37593dd170e3134624928918a5025e02187392b8e1bac17683a70e024f7404d85a92626231c04b87ef016e18cc66240b791b2113419280a7172207b4669409b972e331c6749289194d025e46488c710561f543f7986f193e33145c79333085a32c45e1843b06f100f60008cc30002337400795c71726000c375928927ba328a007c03b08fe0dc43e680010006010c046803d19ce337c64086fd0cde0bbca0f800f2ffa32d201ec08d000600ec23f80010712025c1b888a50f9a074402181bb007a322c6419313118e231440d87ab18fa047c1ed8191032e31fc0b8809b0e1a15ec271862d0762273a01ec0430376023404b82ef02e651dcb04880b02321eb40c9809b016e0ecc34093b305b210cc01e40b7800207442ad89ce812f0e542bb8488810f0bbc02181bb074251dc079934f119a21ca01dc0010006010c046803b19fa33842d2847f06e2021cae394cb190a03cc66440878076010c23f88a503660e2201dc03b08fd015e0dd900e80771bac1d2803b0002000c0e8804300ae06ec807811f010e4f742bd855b12d20ad202bc0030dd60e9401d80011986047c375801b007e1c3400081d100864f74130926519461a3c1f68097200e25a426981f50ab6199a01dc0010006074402186eb011a4f7401d8ce719de32bc6678cdb27f612bc294881b10c6162201dc0430cd200ec0dd900f023e33044d08c9e807700040218cdd1946330c66885a7251204445c995c71901000e00086eb27ba293c0468a6314ae294c0018a5100ea10ac2508a5d08fe1f3452d86fd01d22954386803f0e564f442f7805714b1000e00086eb27ba294c527808d14c61ce452b843b0af6295426f86ff09b214a452e847f0cfe040c01d8a591206000c17781ed1492571c50e403b80765a8c63081df2e5902360468037000201fc051c0010dd631ccadc87090afe179c1a180a3008615f41f880b712d2134c2ad8d91214a29aa05bc38b021e0eb2051c57f2b72000452b8a51149e01d45298a5d0afa171c52a943f14b10236000808d2b7215fc2be80a314ae294452a8a4f00ea294ca1f8a5d0b8e2962051c08d0dd61c242be83f10002074402183430e9a0276384857f2b721bac2ab85590ab603c404e838b06c2140204ec00112d2134c1a983550f010236000803700ff049c52f4037800201fc01b8a56810703fc8338f9f0356447a03fc07f011a01fc04180370e2a00042be82e514a6295437c84df067e37b451e8e9f1d365cdc4279486811b1c542be8650810700dc502407f861e1c54000812700860004529985300d228f201bc7150002049a018c0a5193d00062b9856700621d44121811500fe00dca39856f013a02340418a4f0002168c05b8f8d08ee3e5455982e10ac20ccc1c44001a8e601fc2b7808d0486159c3a686bf0ae21d4405183892eb65bbc4d389e50c721a0419986a300021244315829f0585020e2b3809d0486025c06885a32eb65de41f0808281a3025c04e97951f1a2624041cded010502362b3875100fe00dc2cc809d011a293c6d197e0811b025c8ab8a05071203947ee81ef034636f490a403180620452039c07b00e6135a041d1e323bd00c601b807f0106159c01880d1011a04b405b8571065902362b38087023e159c02197e12d0202d4a6380b3011a37bc038856f2ce1034601b80d0806351cc01b85672eb6582c1f0803101a315c403a8a5c8063021c018816b3005020e01b8567010501fe01b856700fe020e5178097180d01fe2b380370ae21d441c38371114a010c03f86f50596025c63c8329193901fe52f8097195500de2b38037010e294a01bc83d0ace10d470995fd0ae260a42b788a528e603e406b812301a2) (q (ReplayFast.packedGroup 6 0x60e445d887b01eb41e462f40b58dc21cdc45388770ed6518c2d6983905d635e42ab8206803315f438487670d125f0c9ac857302de079400c80f517da2f5c32980b5114e21dc3b5957f198502d62f785f1015a2faa00cc57d02de079438497c326b2006409280f10bde17c405680b5169a2f82092c125169a2f8a078c4ab098a2eac45340198e125f0c00c8bb902de1d9c344935917b22eb438185a901e2194c50784df17a900660b7857d0e121d9c34486472f864d640ab8043028e03c425580190ab605ca00cc36f307a00620abc16f0e121d9c34497c302ae12ac56d8bd5144a06ec1a3415782de194c384857d03ca1d9c34486450c8e5f0c1c593590ae605b42ad836b06de0dc4362983d0e8a0ddc26d801911722b44570815715a505b691e89112e5259c43d94019803253ec0b64173a46e5ca491e416f8e125f0c1c58bca80370dfc00d416da79650141a9413f900600a2077c6c50d960e140af405380a6051206dc10d027e156c48897b8813b3a5caa180a0811f3f1c06d83051f86463c14991ae80f333541f28cb880231ca400840659a32243c6f040338066026a01dc61d07ae362a014ca55022a09cc08a807914c61bfc0148a251492237c462876b00761abca46403b80522894524807914c61bfc46f88c714a6137c0328a3c805301e40478a5700760274077802914bd00ee0b6803b0d1a10ec127408f811e15c40b6ca5d00f2298c08a8a4914a24fa4462876b2dea28ba047c029059601e60b68079011e29740148a5f007603be08a8321049a293c229856b14a101e60478a5d140a13f42b981d102de00a41608079075a03ba0b7ca05011e29742b98a57144a19f40148a5f0a5e15fc049844f14a1023e047816d8ae6295a047c115140a28f40478a52813b298c04e8a49147a22bc50e4029807600a40b690b68053097c524816d144a092438a86910bae045451e8a630e024c5c33b899f119223343ed80292786081452d416d8d0200ec16c89dd05fe026496b879905ae59bcc19416b809e05b20b4c39d1909054e8ab978f242904768db81a31f7503be0c380a0809f15cc02740d586ce248a00cc0a129fa0062027c04f0e1211ca027c15301aa1c24027852f18ad013e0a9804f147a03bc0e8915281df06ec57c404f81de1c2438882c1267e07940a9948318aa19f409d876309d659bc02740ef82a62e1c38480d5023a2be462b8a3d01de153a0a9c1690ec6156c0a941698e121c4409382e507a649020a9c0d50e121b2c35f94dd024e281451281310afe0e8c07090a1037e028208ec709024e0452070c16b280a0dba06ac0d50e2215cc66840d58b061c24388812714a902be04680ab817e002a04cc681049a277425693b2803b00740b48ab2806733746078c3f17250096070851a802b365480080ed015e0094b5085191aa253fc140825f1f4a019c881904f1fba45fc01980d5044600540b780992482054c243877d30061f1c1ef85b303e50266800904f1aa23654a7f828122fe00547d2806704465a847ee80d5006603b405780250a32097cbc2922b02e6108404c8425247a3fa492185cb0b6a3554693811d015505ce80081af1aa105be1fe83d924561024203816e802b0c1c00a91ea82df48f40bd924082d7095ca304169a4fa04ba048c0e10bba5034399406b80d60244b6c415d84ca0ec20acc6730e0a1fe20abc7372925000600081ea8153000405441178002045a0aac00106e905460008d88829f00042f440bf800202fa0a6c00106d1051e0008ae8826f00049f04135800245e2099c0011af504ae0008c58824b00045fb412380022f3a08cc0011b0504560008a608223000467a410f80023602085c0011589040e0008bb681ff000463b40fb8002322207cc0011a8103d60008bf081e7000465e40f180022f72074c00117f5038e0008cd881b3000468140d7800233ea069c00107210346000856c816f00045d340b580022fd2059c98f2aa61352053c0010719028e0e998770c420dbc21f8441013f0bec016409d800234a204dc00119c9025e0008cfe811f4ee4a12948681174ec40459862811b00041c94075803a04ba02ed7212dfa168a02bc6f5074e52643af88c7033e1532023c001199900160008004807b00740ea403b8002038a01bc1bb0085000e07a90648003023402b8047006e000401d8969011e010c001803d182a60ec465876f26ba01d201dc08d006e023c01d80470086000c23f87cd06e2025c1c38c131812301c02b8a2f1816300c37e941f01d20bac02e8c0c812f023402b803b0f9a00dc0478047000600f46038a2f18264c4c9268c09104e4ccc5c2408f8002000c607408d807622942be86eb0e120fc463980430006042c051809d145d011e00095b9008d021e5428ab907ca2a8202ec6eb069d00f601e939f0afa0e5404386eb0e1231cc1c595b907e21d342ad805c810f0004093803d140a1aec524403d8002011c01e800103a20e542e086eb010e15f4384838b2b720fc421b805c810f0e542e086eb000200f40e88387006e160401f870d069e10dc17d835b011e04ac45285690ab207d4081801b0e5614942ed898f2aa608bcb5a80b5115650441998f1b0e8d0176000803709a609d4021405580aa03ea02bc003183500de01b855b00ae10ec2bf805d0002074403fd0470085017627a83b080af00dc01e874b0076) (ReplayFast.packedGroup 6 0x42b981271bd900060008bbd0a12357c60b815118ae004c0404001977a06340008189313500066af80410cea05444478ded133600020c6cd5f177a05442b88d390a1221840dd8dec831315c40208509031215cc6af81510ade0cac9f488c50ed652446f64189977a15cc6af8c170ade0cac6be8bfc80f74b7c03d40078d22001a008c01100f50246048807a8133026403d4025804a01ea0aec15d00f5022e045807a82131a4408440738d2201ca0c3c3e700f5037e06f807a830b0c2403d4017802e01ea067c0cf00f50396072807a81531a440544181890601ea0bfd3b300f505f61b9807a803f007c03d417ba16e01ea0bac691065905be2bb807a82db277403d4169887201ea0adc45900f50566259807a82af0cc403d411b823601ea0a3c4a300f503f634880fc8287250403d413d8c3e01ea09bc51500f504ce229807a8263111403d4125a7a601ea091c20900f5047eb03807a82331e6403d4111926601ea087c6911cdd04162ee807a81f31a9403d40f58b8e01ea078d38500f503be199807a81b70bfc03d40d7ab8a01ea066c6912a95032634892d481870e2c03d40c1a29601ea05dc61500f502de350807a813f1a6c03d404f8d0201ea01bc67d00f500be16c807a8057134403d40278d4601ea010c6ab00f5006636b89cc80270e0c6f6400f85f2027a003c05f000e289400980370026001c007807b17860d1c2be8bc4802715cc0038bc6801f048c003c573001e004c01080190eca01ec336828d009e15f42bf815b000e00ac17e802701e6019c2f685bc80570a3412c4007851a01ec0158137000e072a015c043051a01ec17e84d316de00bc0158c4a805f01ec5b784d300860a340138cb3026226649a68624804f01ec5b784d300860a340154021801e004c3b2828d00f62c7401080c30afa15fc17e8cb516de134c0154021851a09640078013004200643b2807b163a07442be81430afe0bf42698b6f04ba3b32010c07b001e004c58e8765051a0084013857f05fa033465a84d316de03447064027801e004c3b2828d00f60b8c5c98c0f048a009c628809b00260e5414682ed070246d46e8802f19be02dc2f786130fa6337205bc73304665d7a017c02f12da056200cc00f051a00642bf94048033074402180192832156c100401980260d641b29505003215f498c4019802607441ac800b0086181400c830507ea28ba007c0b70afe15cc03d857d03ca0a3402180bb0ac2156c0e897b9122259c410a800e817701ec09381e5017607440078ef30eca024a05dc33f028253f44888266816f15cc2394007971a2d3400340238e3e008a00bc0170b5d02d639280b480ef10fc03b40b58e4207fa03dc07b19910206a8594be80f7030405a8cd500f6321406b8a5d113e15f467e407b810216942c181d114ba305408f81b300f502d604085a5010214a42c5886310a2521c62a409dabca57f4077836e8103027466a80b5010233f406b86e10dfe297445480b519fa035c3188757118a1daca488c14816b15cc67040adaa32019204ec56f19c101ee80695fd24fa01d203cc3672fc1017e027930a80770d9c29e40198916403a009c0130afa1c243b38689071632cc00c81e519a90066009838b0afa3354009857d0e125f0c5e280130afa1c243b386892f860e2c2b98cd10956010c00c802b8176189200cc5730ece1a2448897c300864f2c9d5800f01b60282009c05f0076006438497c326b2225c0098205233e0e8c02140138076004c1f287090ece1a24625401380be1c24be19359112e01e401d8013003215f43b3868900f600ac8d09233040a14a462e402b8e125f0c00c857d0ece1a241c5802a80f712ac07885ef0be202b46298205185501e602f87092f864d6444b803b002600642be87670d120e2c0158cb907ca48cc8d08529040a3192015d35901920fec1fc802b00f654f41098d2480bf017c02185730afa1c242e081e50ece1a2432297c3071606cc2b19405144e027202fc04307161c243b38689003200ec2be81e526b23d540b48079241500ee00987090ece1a241c59359022233c465b8b4d198d004e2be87090ece1a241c593590ae6004c0878d7f0e6e017c1fd83f906ee00ec36a8d77198630cc26f983911721734636405f8ae64d640098019163a02d402f920a816b15f42b993590716004c6bf81e50e121d9c3448d3d00325f0c58e80bb00be484c7e78503027a428202fc3a318d9004e00c857d0e121d9c34486652f860e2c9ac85730026046407c81e507ca02d490580f50bde229c43e92e926aa223432b80b7020a1a5c31a847d052e017a082c68905220a548d08fd52c96041207ad239015a17c409940b58afa0e2c2b9811903ca1c243b386892f864d6406483fb07f25524015803b0e665d4c09985f10515017ec1191a0802700642be87090ece1a24be1838b26b215cc009921500be17bc09283e5246e03241fd8f551fba00ac39982972ea646a202fd2432a9248dc1f28d3f01ea21dc3b5805f1845004e2be87090ece1a24be1838b26b215cc66184df016a17bc09283e50026051c7aa927b2416156c58e8a270196052a0a3c703071615cc0568d79137223fa009c5730e121d9c2be8cc3016a17bc00c864703ca1cac362855b163a0dbc1db8012824b17bc69f81e50be202b469d40b58dc2006438487670d120e2c2b980b51a7e)))) (q (q (ReplayFast.packedGroup 6 0x295437f82bb118a1dac50e866100590046018801100660aec462876b27fe294a008c037143a00d4014802f0032007c0084037806a00a40188755005e015c50e403580621d5401a8a5f0596006450e81630cc21c7201ac031005e1c3452986e1147a1c040b194a70cb2049452c403380621c0451e403194c6003c017c115006200a4003802e806304542be802f94c6194c32188c50ed600b6abf8a52805700b416280212e4216541b38039005e00ac067856102ee027c01980ef012a096c512814309f500ae0158035005e165401887328057008401c802d006a00bc2ca87330bde00ac128849d06ce12f401b927d05fa19940208371145e363408a4041858a0a1c084980314a500de0108039000e166401a802f0b2a1ccc2f780432e42127425c8a51022a298c98d92f100dd00d602197210b320d9ca0c8200805f008401c801900575d44021802d058a0084b90859906ce054c01580e6805b01a4010803900865c842ca859906ce00b40678177016e027c88d8095023900b6016857500865c842cc836726320802016c02100725c842ca859906ce019c07b8043019a00b40a9820105564c2417e8174805b043c2fa873280570d6401c4021805a008401a8599005a00ac0179504806b24fc016403382b2033a017c365020d00b62cc802d00c21664b90802f008500b602197210b3200b4017d27d1d2d00b62b797210b2a1664019879108325d4404496e108b6044c323855f006a02040bb80370e66085c1e3802d005e04042e140378086621c74b403580863a5c00c85528067166403c402b80c200861ac893e802b5a742d14011804e004400a80430ade1674014801d0402154c2df4011804e167400880270b3a15c4a8c80150ade01740104011804e15c4a8c80150ade00447ca93f1004341bc014401586ce010c2b88005005600440678017013e03940a985d903dd00460029157008615bc2b885830b2a152400a951900a63d84b389891008242cc8368149023e0084bca8011006500ae01580430ade15c401a804701c6025c6be812a806b00d464f8cab194235f462440358cbe00d436b871d074e313cc168c4a806b335c65d8a87199500ae0228367008615bc2b88035004e168c01b802b27e2054a01ac0350ae6357a01ac04506ce010c2b785710ae6033c00b80bb093a1664015809f006a05cc1b682010b7e021a022c367008615bc2b885730a4e165c2ca80690a920054a8c80531ec259c4c48804102162a8453b8a9520da5d0c08f8ab0806f028c00e80288067019c8ab923d23d642cc9158229008a1ea2018c367000a010c2b785710b4605d4039842300fa03ac00ac20129a207ba002c0430ade15c42cc85970b26009c00296fd2e7661b4b5d801500da511c3d9892319420d6456e80a4805f08ec0f34015aeb616642cb8593000a5aecb9d806d2df60f62002d75b005e009c2c985970b3215c40029803002a00c2017d459077e18fa013c5710b2e166400b8068804b0ea41d381028047093404c802f02da05bc01a807b0762046400c401d80b601d2007c5730102003c01b8561027602ba007c069004a003c0af801d0102017c2bf803714ae07440138022803b020402f8043004a15fc0078037024e074407a815f0e6617bc013802300660bf408d80d10039009e029974702760232012c025086a06142be95b70afe00dc03180272a32024c0b4806b018e04f2031d511030d00962be95b70afe00944c7929300be032c03140258afa00940938028804b003c2be857f01860eb4adb80b3131e05b4949809102ca0092031c0270086008c23980c30afe00dc1d580b3131e04bc2ab85590276053cbb8806500420d542404027804611cc0618043006e061421a808102760d5c0a780648047010c779857f0afa003c28e8141004631bcbdc40238afa050403480f5001e030cadb87330bde01c493e80370ab203440c280811b1e04ec1ab8d6d145e045452c8c3f1439003e01b857d135649ec0078185004603e44f280808047003c0c2857d05ca1c24061872300460d5c1b08062804715f4172927b267e003c0118723020a059c0bd80c3063a0eac2bf857d004a00dc38483ea804b010c0aa80d3015a04fa007c57d05ca15fc93d84e10186035c00783ab0101003e2be927b05ca15fc06584e101ea5e54021933f01863d5403b800f004a00840b08723004e05ec05c8ef2804f157c779400f806e15f4172927b13560b840138081027611042ae800f040501a6041808080a7014c0344083803202ba034d3cd026d015e128814680970d641ae801904a2039413180db0c8a012c0999404809700bc0bf80f103024b2a00cc0190096074200cc33f0002006409383670ade015c04180692245020e02182c904c65db2034c3672bfa010c5bb8b8904c6020c6ff835903163efa02bd27d26322e2200cc01900970cfc000804a8033094400c8057000e04ca02bc01900ae28945178251087604cc3ca81171abd015e14680010e8e0ed4c414019867e000452b8a2f008607448928135003228f40908a5f00ae298c003803700be05ac049943c80af010c03481630b0a2f4c31a8056824329440dd8cb4822f045452f812114b1038608b8a5681b7094409880db01c10216aa18084814f26dc0104081814e05540054041a2ae42cc0d09214807315bc0144013a0ca2acc0c780388003) (ReplayFast.packedGroup 5 0x49f42a14005800a49f402181d100e9001693e80030086009c03a4003800600241b38043002e15cc00285af000e1e9cbf082630109001e0018009000a16bcb4e8016800b005c002800301020024003800b0036010c2b7931901a9002eb5d96f930ca117c04080190272002a002c00306ce0024002401b8006037400bc003001b0d9c021801d0ade53f401e4005af920012005c59706ca0d6404480291aba5aec39980c530c9002600185990086000c02c80210039000e0938003008600240e8801c800707440018009002e49f400d8557011a003425280432bca3bcc096800b01924a94068401b8012005c93e8043000602040038ef3011a160424c834501a1005e016800900863c6c13180a100060dc41d8808d076a09440198315037603f48a7801701a10026001801b00121d540e8946d0ab6010cbf0826302a50026012857d001100960e88ce731ba00c2004c00901b2002409a8043000e05c4001837101f604ac0718399035a4a2a004c02f0012194c00183710e8a22cc93a817118b6336c015803506be009402181d131ba562201ac65306e21d144598c5b24ea322c9cf9484805705c41b8839506b25214645400999ce001c6288b1d190233440048cc28037000c040835906be0272005c49715ed000e001927d00160744015801b0063156c8ab401b808606ec070400383a20fd483280d120ca000c00bc011024e005c2ab855b03a210d4017849d01022ebc0578043002200d4018801b014100d612880ef028e00fc2d84031802200c478d835504fe080c2dc401b84c63c6a00bc1d1002e156c0218435005e127400d927d006a05745ff401b893a00bc0188011024e010c21a8f1b04c6022c779814700361b14040815d029900d693e8011024e098c0ad814508da029c2c0811f0b8a02d430b40318062004200bc55b03a2004400b8031816200aa00bc011024e0dc401780430aae156c0e88435093a02040578251027600cc0dd84b50956005c3298c01117622cc43f924d006216043868035254a18b478d846904c61fc40a580a8806b010c008821b1e3632fc131814b307500c633280430ab600442bd84991de6577cadb87270e6a0cbc0184017810200d402183b5002e0c4a01ac37901e500ce02181e1013609ac673403188863c6c234820d0fe2450424a88d7229100be007802d800e0202015c011017a010a014c0ed252d009698c94f0802f009407483a301fd004608a802d006a00a400883710062295c01d817702f200ac1b38571005e0064128816d01ae007c00b8a25280a597c2a4854710d604a40918a2f01be023a018c0310b0600d40148755005e015c016c0350062)) (q (ReplayFast.packedGroup 3 0x7c2b780432632001c02681cf298e002601183b4800f001400182631b32012c04640018102006419f8001011a02fc8e94005801a074400181270012001400380810b62051c1da803f0e1a002c2a2807e800b000c00b8005009e05f4009816c802f0234003800501020dac00b86b5000603b40888048802f001440180bf03a20d9c0c140078036191c0018007002e001478d401b8c9a191c00d40178c9a191c00b801b8276020200bc6470006020412b863901820742003c457011500160028367000d002e362814d0101001e0e8927d0086411c00280030012001c1da82a9056e0ac40ab80d08013000c00740078086) (q (ReplayFast.packedGroup 2 0x4c24a0c807102be00046cc946b2ded0006000804300d20014005800d2a865064399810d0ac23674001835f011a0564025802302625ee465a8055181e0144661400d80860014001800d011a012c74b400d8086366413181ce801757f400240078ab60012000c367000a000401080148003001400180810002) (ReplayFast.packedGroup 1 0x22000c002800f00010016001802703a10006040800300020024002800106b202aa000c00700d20014005800d2a86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33373 : (runProg 6 (evenMask 217) (s33373,get4 s33373 0) p33373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h106 h109 h111 h118 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s33373 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3586,Z7071,(R u1 Z4 1)⟩,⟨Z924,(R (R (R Z4736 u78 78) u79 79) u91 91),(R (R (R Z7765 u46 46) u64 64) u128 128),Z924⟩,⟨(R u4 Z1825 4),(R (R Z5322 u90 90) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2678,Z6182,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z176 1),Z3801,Z7221,(R u1 Z176 1)⟩,⟨Z1119,(R Z4855 u78 78),Z1119,Z1119⟩,⟨(R u111 Z2005 111),(R (R Z5514 u32 32) u96 96),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2836 117),Z6462,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4047 u78 78),(R (R Z7391 u64 64) u128 128),(R u1 Z395 1)⟩,⟨Z1296,(R (R Z4957 u79 79) u91 91),Z1296,Z1296⟩,⟨Z2193,(R (R Z5651 u32 32) u96 96),Z2193,Z2193⟩,⟨(R u57 Z3012 57),Z6737,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z655,(R (R Z4433 u32 32) u96 96),(R (R Z7566 u64 64) u128 128),Z655⟩,⟨Z1518,(R Z5056 u79 79),Z1518,Z1518⟩,⟨(R u111 (R Z2452 u79 79) 111),Z5845,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3372,Z6908,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R (R Z7117 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z980 4),(R (R Z4758 u78 78) u106 106),(R (R Z7802 u64 64) u128 128),(R u4 Z980 4)⟩,⟨(R u68 Z1862 68),(R (R Z5363 u90 90) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2709,Z6254,Z2709,Z2709⟩⟩,⟨⟨Z249,Z3854,(R (R Z7264 u64 64) u128 128),Z249⟩,⟨Z1158,(R Z4875 u78 78),Z1158,Z1158⟩,⟨Z2032,(R (R Z5589 u32 32) u96 96),Z2032,Z2032⟩,⟨Z2904,(R Z6518 u46 46),Z2904,Z2904⟩⟩,⟨⟨Z461,(R Z4128 u90 90),Z7439,Z461⟩,⟨Z1364,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1364,Z1364⟩,⟨(R u111 Z2233 111),Z5689,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3087,Z6773,Z3087,Z3087⟩⟩,⟨⟨Z711,(R (R Z4458 u32 32) u96 96),(R (R Z7617 u64 64) u128 128),Z711⟩,⟨Z1569,Z5137,Z1569,Z1569⟩,⟨Z2498,Z5958,Z2498,Z2498⟩,⟨Z3427,Z6936,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3707,(R (R Z7151 u64 64) u128 128),Z88⟩,⟨(R u68 Z1016 68),(R (R Z4804 u78 78) u91 91),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z1016 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5409 u90 90),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2736 53),Z6322,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z304,Z3880,Z7301,Z304⟩,⟨Z1180,(R Z4901 u78 78),Z1180,Z1180⟩,⟨Z2060,(R (R (R Z5608 u32 32) u96 96) u106 106),Z2060,Z2060⟩,⟨(R u121 Z2932 121),Z6602,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4276 u90 90) u106 106),(R (R Z7467 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R Z5008 u79 79),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨Z2274,Z5736,Z2274,Z2274⟩,⟨(R Z3180 u64 64),(R Z6825 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z771,Z4552,(R Z7669 u46 46),Z771⟩,⟨(R u65 Z1694 65),(R (R Z5236 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2601,(R (R Z6026 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3488,Z6983,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3759,(R Z7184 u46 46),(R u68 Z160 68)⟩,⟨Z1079,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1079,Z1079⟩,⟨Z1959,(R (R Z5467 u91 91) u106 106),Z1959,Z1959⟩,⟨(R u53 Z2762 53),(R Z6386 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R Z7352 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R Z1229 u96 96),(R Z4932 u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2093 57),(R (R Z5634 u32 32) u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2952 57),Z6682,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4344 u91 91),(R (R Z7500 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1484,(R Z5036 u79 79),Z1484,Z1484⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z5783 u106 106),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R u111 Z3254 111),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u65 Z845 65),Z4652,(R (R Z7711 u64 64) u128 128),(R u65 Z845 65)⟩,⟨(R Z1764 u106 106),(R Z5271 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2649,Z6114,Z2649,Z2649⟩,⟨Z3546,Z7037,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3594,Z7076,(R u1 Z14 1)⟩,⟨Z940,(R (R Z4740 u78 78) u79 79),(R Z7778 u46 46),Z940⟩,⟨(R u4 Z1833 4),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2684,Z6206,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z206 65),Z3826,(R Z7234 u46 46),(R u65 Z206 65)⟩,⟨(R Z1127 u118 118),(R (R Z4861 u78 78) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2010,(R (R Z5519 u32 32) u96 96),Z2010,Z2010⟩,⟨(R u117 Z2846 117),(R Z6478 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4070 u32 32) u79 79) u96 96),(R (R Z7410 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1305,(R (R Z4965 u79 79) u91 91),Z1305,Z1305⟩,⟨(R Z2212 u47 47),Z5659,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3026 121),(R Z6744 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z663,(R (R Z4443 u32 32) u96 96),Z7579,Z663⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5102 u32 32) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2476 u46 46) u47 47),Z5858,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3380,Z6917,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,(R (R Z7127 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z987 4),(R Z4781 u78 78),(R Z7813 u46 46),(R u4 Z987 4)⟩,⟨Z1871,(R (R Z5375 u90 90) u106 106),Z1871,Z1871⟩,⟨Z2715,Z6273,Z2715,Z2715⟩⟩,⟨⟨Z264,Z3861,(R (R Z7277 u64 64) u128 128),Z264⟩,⟨Z1163,(R Z4889 u78 78),Z1163,Z1163⟩,⟨Z2036,(R (R Z5594 u32 32) u96 96),Z2036,Z2036⟩,⟨(R (R Z2909 u118 118) u128 128),Z6534,(R (R Z2909 u118 118) u128 128),(R (R Z2909 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4202 u32 32) u96 96),Z7447,(R (R Z490 u90 90) u106 106)⟩,⟨Z1397,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1397,Z1397⟩,⟨Z2243,Z5695,Z2243,Z2243⟩,⟨Z3098,Z6781,Z3098,Z3098⟩⟩,⟨⟨Z719,(R (R Z4465 u32 32) u96 96),(R (R (R Z7629 u46 46) u64 64) u128 128),Z719⟩,⟨Z1573,Z5177,Z1573,Z1573⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5974,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3445,(R Z6942 u46 46),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3713,(R (R Z7162 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1937,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1937,Z1937⟩,⟨(R u117 Z2747 117),Z6342,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z330,Z3884,Z7311,Z330⟩,⟨Z1189,(R Z4909 u79 79),Z1189,Z1189⟩,⟨Z2070,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2070,Z2070⟩,⟨(R u121 Z2937 121),Z6622,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4296 u90 90),(R (R Z7473 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1447,(R (R Z5012 u79 79) u106 106),Z1447,Z1447⟩,⟨Z2287,(R Z5755 u106 106),Z2287,Z2287⟩,⟨(R (R Z3184 u46 46) u64 64),Z6834,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R Z783 u32 32),(R Z4567 u106 106),(R (R Z7681 u64 64) u128 128),(R Z783 u32 32)⟩,⟨Z1712,(R (R Z5242 u32 32) u96 96),Z1712,Z1712⟩,⟨(R Z2608 u118 118),Z6042,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3498,(R (R Z7000 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3763,Z7192,(R u68 Z164 68)⟩,⟨Z1090,(R Z4840 u78 78),Z1090,Z1090⟩,⟨Z1968,(R Z5476 u91 91),Z1968,Z1968⟩,⟨(R u53 Z2808 53),Z6406,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4004 u78 78),(R Z7358 u46 46),(R u68 Z366 68)⟩,⟨(R Z1234 u96 96),(R Z4936 u79 79),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5638 u32 32) u96 96),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2956 57),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4362 u91 91),Z7514,(R u68 Z589 68)⟩,⟨(R Z1496 u125 125),(R Z5041 u79 79),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u109 Z2382 109),Z5798,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3317,Z6886,Z3317,Z3317⟩⟩,⟨⟨Z864,Z4679,(R Z7728 u46 46),Z864⟩,⟨Z1789,Z5283,Z1789,Z1789⟩,⟨Z2661,Z6130,Z2661,Z2661⟩,⟨Z3555,(R Z7049 u46 46),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7087,(R u1 Z18 1)⟩,⟨Z966,(R (R Z4745 u78 78) u79 79),(R Z7787 u46 46),Z966⟩,⟨(R u4 Z1838 4),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2693,(R Z6218 u46 46),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z213 65),Z3830,Z7242,(R u65 Z213 65)⟩,⟨Z1134,(R (R Z4865 u78 78) u106 106),Z1134,Z1134⟩,⟨(R u111 Z2014 111),Z5528,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2859,Z6498,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z428 65),(R Z4080 u79 79),Z7425,(R u65 Z428 65)⟩,⟨Z1313,(R Z4975 u79 79),Z1313,Z1313⟩,⟨Z2219,(R Z5666 u106 106),Z2219,Z2219⟩,⟨(R u121 Z3037 121),Z6759,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4447 u32 32) u96 96),Z7586,(R Z675 u46 46)⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R Z5118 u32 32) u96 96),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u111 Z2482 111),Z5864,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3386,Z6922,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3682,(R Z7133 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4787 u78 78) u90 90),(R Z7823 u46 46),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),(R Z5387 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2721 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z277,Z3868,(R Z7288 u46 46),Z277⟩,⟨Z1169,(R Z4893 u78 78),Z1169,Z1169⟩,⟨Z2046,(R (R (R Z5598 u32 32) u96 96) u106 106),Z2046,Z2046⟩,⟨(R u57 Z2917 57),Z6550,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z512,(R (R (R Z4261 u32 32) u90 90) u96 96),Z7453,Z512⟩,⟨Z1410,(R Z4995 u79 79),Z1410,Z1410⟩,⟨Z2253,Z5706,Z2253,Z2253⟩,⟨Z3102,Z6788,Z3102,Z3102⟩⟩,⟨⟨(R Z730 u47 47),(R Z4476 u106 106),(R (R Z7642 u64 64) u128 128),(R Z730 u47 47)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z5209 u32 32) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5990,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3460,(R Z6967 u46 46),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3719,(R (R Z7172 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1948 u46 46),(R (R (R Z5436 u32 32) u91 91) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2754 53),Z6354,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3911 u90 90),Z7327,(R u4 Z335 4)⟩,⟨(R Z1207 u32 32),(R (R Z4921 u79 79) u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2076,(R (R Z5618 u32 32) u96 96),Z2076,Z2076⟩,⟨(R u121 Z2944 121),(R Z6638 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4314 u91 91),(R Z7479 u46 46),(R u4 Z560 4)⟩,⟨Z1470,(R (R Z5018 u79 79) u106 106),Z1470,Z1470⟩,⟨(R Z2292 u106 106),(R Z5770 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R (R Z3208 u118 118) u125 125) u128 128),(R (R Z6847 u64 64) u128 128),(R (R (R Z3208 u118 118) u125 125) u128 128),(R (R (R Z3208 u118 118) u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4579 u106 106),Z7688,(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1734,(R (R Z5246 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2613,Z6078,Z2613,Z2613⟩,⟨Z3527,(R (R Z7015 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3780,Z7197,(R u68 Z168 68)⟩,⟨Z1103,(R Z4845 u78 78),Z1103,Z1103⟩,⟨(R Z1975 u118 118),(R Z5493 u91 91),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u53 Z2818 53),Z6422,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4012 u78 78) u106 106),Z7365,(R u68 Z373 68)⟩,⟨(R u57 Z1248 57),(R (R Z4940 u79 79) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,(R (R Z5643 u32 32) u96 96),Z2151,Z2151⟩,⟨(R (R Z2998 u90 90) u106 106),Z6716,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨Z599,(R (R Z4421 u32 32) u96 96),(R Z7527 u46 46),Z599⟩,⟨Z1500,(R Z5045 u79 79),Z1500,Z1500⟩,⟨(R u111 (R u109 Z2429 109) 111),Z5811,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3339,(R Z6897 u46 46),Z3339,Z3339⟩⟩,⟨⟨Z887,Z4692,(R Z7744 u46 46),Z887⟩,⟨Z1808,Z5296,Z1808,Z1808⟩,⟨Z2667,Z6146,Z2667,Z2667⟩,⟨Z3568,Z7057,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7098,(R u65 Z23 65)⟩,⟨Z970,(R (R Z4749 u78 78) u79 79),Z7797,Z970⟩,⟨(R u68 Z1854 68),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2701,Z6238,Z2701,Z2701⟩⟩,⟨⟨Z225,Z3837,(R (R Z7256 u64 64) u128 128),Z225⟩,⟨Z1151,(R Z4871 u78 78),Z1151,Z1151⟩,⟨(R u111 Z2023 111),Z5571,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z2883 u64 64),Z6510,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z440,(R Z4104 u79 79),Z7429,Z440⟩,⟨Z1349,(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),Z1349,Z1349⟩,⟨Z2224,Z5675,Z2224,Z2224⟩,⟨(R Z3073 u64 64),Z6767,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z706,(R (R Z4453 u32 32) u96 96),(R (R Z7596 u64 64) u128 128),Z706⟩,⟨Z1565,(R (R Z5123 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u111 Z2489 111),Z5869,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3418,(R Z6928 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3690,(R Z7141 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4797 u78 78) u90 90),(R (R Z7832 u64 64) u128 128),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),(R Z5403 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2726 53),Z6306,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z290,Z3876,Z7295,Z290⟩,⟨Z1176,(R Z4897 u78 78),Z1176,Z1176⟩,⟨Z2053,(R (R Z5604 u32 32) u96 96),Z2053,Z2053⟩,⟨(R u57 Z2922 57),Z6578,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z518,(R Z4268 u90 90),(R Z7457 u46 46),Z518⟩,⟨(R Z1419 u32 32),(R Z5000 u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2264,Z5721,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6805 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z760,Z4496,(R (R Z7659 u64 64) u128 128),Z760⟩,⟨Z1659,(R (R Z5222 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2582,Z6006,Z2582,Z2582⟩,⟨Z3469,Z6977,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3727,Z7178,(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1952,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1952,Z1952⟩,⟨(R u53 Z2758 53),Z6370,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3984 u78 78),(R Z7339 u46 46),(R u4 Z345 4)⟩,⟨Z1212,(R Z4925 u79 79),Z1212,Z1212⟩,⟨Z2080,(R (R Z5623 u32 32) u96 96),Z2080,Z2080⟩,⟨(R u57 Z2948 57),(R Z6658 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4326 u91 91),(R (R Z7488 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1476,(R Z5025 u79 79),Z1476,Z1476⟩,⟨(R u111 (R u109 Z2323 109) 111),(R Z5778 u106 106),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R Z3233 u64 64),(R (R Z6868 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4599,(R Z7701 u46 46),(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),Z5263,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2639,(R (R Z6098 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3539,(R (R Z7026 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3787,Z7208,(R u68 Z172 68)⟩,⟨Z1110,(R (R Z4849 u78 78) u106 106),Z1110,Z1110⟩,⟨(R Z1998 u47 47),(R (R Z5509 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2822 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z384,(R Z4036 u78 78),(R (R Z7376 u64 64) u128 128),Z384⟩,⟨(R u121 Z1279 121),(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2161 u46 46),(R (R Z5647 u32 32) u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3002 57),Z6732,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4426 u32 32) u96 96),(R (R Z7538 u64 64) u128 128),(R u109 Z645 109)⟩,⟨Z1508,(R Z5052 u79 79),Z1508,Z1508⟩,⟨(R u111 Z2435 111),Z5839,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3353,Z6904,Z3353,Z3353⟩⟩,⟨⟨(R Z914 u90 90),Z4714,(R (R Z7758 u64 64) u128 128),(R Z914 u90 90)⟩,⟨Z1816,Z5311,Z1816,Z1816⟩,⟨Z2671,(R (R Z6166 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3577,(R Z7064 u46 46),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,Z7072,(R u1 Z8 1)⟩,⟨Z926,(R (R Z4737 u78 78) u79 79),(R (R Z7768 u64 64) u128 128),Z926⟩,⟨(R u4 Z1827 4),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2679,Z6186,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z180 1),Z3806,(R (R Z7226 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R Z1124 u118 118),(R Z4857 u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2007,(R (R Z5516 u32 32) u96 96),Z2007,Z2007⟩,⟨(R u117 Z2843 117),Z6466,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4060 u79 79) u90 90),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1299,(R (R Z4959 u79 79) u91 91),Z1299,Z1299⟩,⟨Z2198,(R (R Z5652 u32 32) u96 96),Z2198,Z2198⟩,⟨(R u57 Z3013 57),Z6738,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z657,(R (R Z4434 u32 32) u96 96),(R Z7574 u46 46),Z657⟩,⟨Z1519,Z5069,Z1519,Z1519⟩,⟨Z2454,Z5848,Z2454,Z2454⟩,⟨Z3373,Z6910,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,Z7119,(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R Z4764 u78 78),(R Z7804 u46 46),(R u4 Z982 4)⟩,⟨(R u68 Z1863 68),(R Z5366 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2710,Z6258,Z2710,Z2710⟩⟩,⟨⟨Z250,Z3858,Z7266,Z250⟩,⟨Z1160,(R Z4883 u78 78),Z1160,Z1160⟩,⟨Z2033,(R (R Z5591 u32 32) u96 96),Z2033,Z2033⟩,⟨(R (R Z2906 u118 118) u128 128),Z6526,(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨Z462,(R (R Z4138 u32 32) u96 96),(R Z7440 u46 46),Z462⟩,⟨Z1367,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1367,Z1367⟩,⟨(R u111 Z2234 111),Z5692,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3092,(R Z6775 u46 46),Z3092,Z3092⟩⟩,⟨⟨Z713,(R (R Z4461 u32 32) u96 96),(R (R Z7622 u64 64) u128 128),Z713⟩,⟨Z1570,Z5144,Z1570,Z1570⟩,⟨(R Z2506 u128 128),Z5962,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3428,Z6937,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3708,(R Z7154 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R (R Z4809 u78 78) u91 91),(R (R (R Z7851 u46 46) u64 64) u128 128),Z1023⟩,⟨Z1924,(R Z5412 u90 90),Z1924,Z1924⟩,⟨(R u117 Z2742 117),Z6326,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z317,Z3881,Z7302,Z317⟩,⟨Z1181,(R Z4902 u78 78),Z1181,Z1181⟩,⟨Z2064,(R (R (R Z5610 u32 32) u96 96) u106 106),Z2064,Z2064⟩,⟨(R u121 Z2933 121),Z6606,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4290 u90 90),Z7468,(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5009 u79 79),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2276,Z5742,Z2276,Z2276⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6828 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z773,(R Z4556 u106 106),(R (R Z7672 u64 64) u128 128),Z773⟩,⟨(R u65 Z1698 65),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z6030,Z2602,Z2602⟩,⟨Z3489,(R Z6988 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3760,(R (R Z7187 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1082,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1082,Z1082⟩,⟨Z1961,(R (R Z5468 u91 91) u106 106),Z1961,Z1961⟩,⟨(R u53 Z2763 53),Z6394,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z3999 u32 32) u78 78) u96 96),Z7353,(R u4 Z353 4)⟩,⟨(R Z1230 u96 96),(R Z4933 u79 79),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5635 u32 32) u96 96),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2953 57),(R (R Z6685 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4346 u91 91),(R Z7508 u46 46),(R u68 Z583 68)⟩,⟨Z1485,(R Z5037 u79 79),Z1485,Z1485⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5784 u106 106),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u111 Z3256 111),(R (R Z6883 u64 64) u128 128),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u65 Z849 65),Z4656,(R Z7719 u46 46),(R u65 Z849 65)⟩,⟨Z1765,(R Z5272 u106 106),Z1765,Z1765⟩,⟨Z2658,Z6118,Z2658,Z2658⟩,⟨Z3547,Z7038,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,Z7077,(R u1 Z15 1)⟩,⟨Z950,(R (R (R Z4741 u78 78) u79 79) u106 106),(R (R Z7781 u64 64) u128 128),Z950⟩,⟨(R u4 Z1834 4),(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2690,Z6210,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z207 65),Z3827,(R (R Z7237 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R Z1128 u118 118),(R (R Z4862 u78 78) u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u111 Z2011 111),(R (R Z5520 u32 32) u96 96),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2847 117),Z6486,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4071 u32 32) u79 79) u96 96),Z7412,(R u65 Z422 65)⟩,⟨Z1310,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1310,Z1310⟩,⟨Z2213,Z5662,Z2213,Z2213⟩,⟨(R u121 Z3027 121),(R (R Z6747 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z664,(R (R Z4444 u32 32) u96 96),Z7580,Z664⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5115 u32 32) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5859,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3382,Z6919,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,Z7128,(R u65 Z33 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4784 u78 78) u90 90) u91 91),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z989 4)⟩,⟨(R u53 Z1874 53),(R (R Z5376 u90 90) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2716,Z6274,Z2716,Z2716⟩⟩,⟨⟨Z270,Z3862,(R Z7279 u46 46),Z270⟩,⟨Z1164,(R Z4890 u78 78),Z1164,Z1164⟩,⟨Z2038,(R (R Z5595 u32 32) u96 96),Z2038,Z2038⟩,⟨(R (R Z2911 u118 118) u128 128),Z6538,(R (R Z2911 u118 118) u128 128),(R (R Z2911 u118 118) u128 128)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4228,Z7448,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1398,(R Z4991 u79 79),Z1398,Z1398⟩,⟨Z2245,Z5697,Z2245,Z2245⟩,⟨(R Z3099 u128 128),Z6783,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z722,(R (R Z4466 u32 32) u96 96),(R (R Z7632 u64 64) u128 128),Z722⟩,⟨Z1594,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5978,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3452,(R (R Z6945 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3715,(R Z7163 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4822 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1945 u46 46),(R (R (R Z5432 u32 32) u91 91) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2748 117),(R (R Z6345 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3885,(R (R Z7319 u64 64) u128 128),(R Z332 u79 79)⟩,⟨Z1195,(R Z4917 u79 79),Z1195,Z1195⟩,⟨Z2071,(R (R (R Z5614 u32 32) u96 96) u106 106),Z2071,Z2071⟩,⟨(R u121 Z2938 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4300 u90 90),Z7474,(R u4 Z554 4)⟩,⟨Z1449,(R (R Z5014 u79 79) u106 106),Z1449,Z1449⟩,⟨(R Z2289 u106 106),(R Z5756 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3203,(R Z6835 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R Z784 u32 32),(R Z4570 u106 106),(R Z7683 u46 46),(R Z784 u32 32)⟩,⟨Z1723,(R (R Z5243 u32 32) u96 96),Z1723,Z1723⟩,⟨(R Z2609 u118 118),Z6054,(R Z2609 u118 118),(R Z2609 u118 118)⟩,⟨Z3501,Z7004,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3775,Z7193,(R u68 Z165 68)⟩,⟨Z1093,(R Z4842 u78 78),Z1093,Z1093⟩,⟨(R Z1971 u118 118),(R Z5478 u91 91),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u53 Z2809 53),Z6410,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4008 u78 78),(R (R Z7361 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1235,(R (R (R Z4937 u79 79) u90 90) u91 91),Z1235,Z1235⟩,⟨Z2138,(R (R Z5639 u32 32) u96 96),Z2138,Z2138⟩,⟨(R u121 Z2973 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4368 u91 91),(R Z7518 u46 46),(R u68 Z590 68)⟩,⟨(R Z1497 u125 125),(R Z5042 u79 79),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2388,Z5802,Z2388,Z2388⟩,⟨Z3331,Z6888,Z3331,Z3331⟩⟩,⟨⟨Z879,Z4683,(R (R (R Z7729 u46 46) u64 64) u128 128),Z879⟩,⟨Z1790,Z5292,Z1790,Z1790⟩,⟨Z2662,Z6134,Z2662,Z2662⟩,⟨Z3563,(R (R Z7052 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7091 u46 46),(R u65 Z20 65)⟩,⟨(R Z967 u91 91),(R (R Z4746 u78 78) u79 79),(R (R Z7790 u64 64) u128 128),(R Z967 u91 91)⟩,⟨(R u68 Z1848 68),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2694,Z6226,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z214 65),Z3831,(R (R Z7247 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1135,(R (R Z4866 u78 78) u106 106),Z1135,Z1135⟩,⟨(R u111 Z2018 111),Z5531,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2878,Z6501,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4084 u79 79) u106 106),Z7426,(R u65 Z430 65)⟩,⟨Z1346,(R Z4977 u79 79),Z1346,Z1346⟩,⟨(R u111 Z2220 111),(R Z5668 u106 106),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z3039 121),(R Z6760 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4449 u32 32) u96 96),(R (R Z7587 u64 64) u128 128),(R Z676 u46 46)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z5120 u32 32) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2484 111),Z5865,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3413,Z6923,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3683,(R (R Z7136 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z4789 u78 78) u90 90) u106 106),(R (R Z7826 u64 64) u128 128),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R Z5398 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),Z6294,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3873,(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z279 u78 78)⟩,⟨Z1172,(R Z4894 u78 78),Z1172,Z1172⟩,⟨Z2047,(R (R Z5599 u32 32) u96 96),Z2047,Z2047⟩,⟨(R u57 Z2918 57),(R Z6554 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z514,(R (R (R Z4262 u32 32) u90 90) u96 96),Z7454,Z514⟩,⟨(R Z1415 u32 32),(R Z4996 u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2254,(R Z5713 u106 106),Z2254,Z2254⟩,⟨(R Z3103 u128 128),(R Z6789 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z731 u47 47),Z4480,(R Z7648 u46 46),(R Z731 u47 47)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5210 u91 91),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2560,Z5994,Z2560,Z2560⟩,⟨Z3462,(R (R Z6970 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3721,Z7173,(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1949 u46 46),(R (R (R Z5437 u32 32) u91 91) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2755 53),Z6358,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3915 u91 91),(R (R Z7331 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R Z1208 u32 32),(R (R Z4922 u79 79) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2077,(R (R Z5619 u32 32) u96 96),Z2077,Z2077⟩,⟨(R (R u121 Z2945 121) u125 125),Z6646,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4316 u91 91),(R (R Z7482 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1471,(R (R Z5019 u79 79) u106 106),Z1471,Z1471⟩,⟨Z2293,(R Z5774 u106 106),Z2293,Z2293⟩,⟨(R (R Z3209 u118 118) u125 125),(R (R Z6855 u64 64) u128 128),(R (R Z3209 u118 118) u125 125),(R (R Z3209 u118 118) u125 125)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4582 u106 106),(R Z7693 u46 46),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1735,Z5254,Z1735,Z1735⟩,⟨Z2623,Z6082,Z2623,Z2623⟩,⟨Z3530,(R Z7018 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3782,(R Z7198 u46 46),(R u68 Z169 68)⟩,⟨Z1104,(R Z4846 u78 78),Z1104,Z1104⟩,⟨(R Z1976 u118 118),(R Z5494 u91 91),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u53 Z2819 53),Z6426,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4016 u78 78),(R Z7366 u46 46),(R u68 Z377 68)⟩,⟨(R u57 Z1253 57),(R (R Z4950 u79 79) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2157 u46 46),(R (R Z5644 u32 32) u96 96),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2999,Z6719,Z2999,Z2999⟩⟩,⟨⟨Z602,(R (R Z4422 u32 32) u96 96),(R (R Z7530 u64 64) u128 128),Z602⟩,⟨Z1505,(R Z5046 u79 79),Z1505,Z1505⟩,⟨(R u111 (R u109 Z2430 109) 111),Z5812,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3341,(R (R Z6900 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z890,Z4702,(R (R Z7747 u64 64) u128 128),Z890⟩,⟨Z1813,Z5297,Z1813,Z1813⟩,⟨Z2668,Z6150,Z2668,Z2668⟩,⟨Z3569,Z7058,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7103 u46 46),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R (R Z4750 u78 78) u79 79),Z7798,(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2703,Z6242,Z2703,Z2703⟩⟩,⟨⟨Z228,Z3839,Z7259,Z228⟩,⟨Z1155,(R Z4872 u78 78),Z1155,Z1155⟩,⟨Z2026,Z5583,Z2026,Z2026⟩,⟨Z2891,Z6513,Z2891,Z2891⟩⟩,⟨⟨Z450,(R Z4108 u79 79),(R Z7430 u46 46),Z450⟩,⟨Z1355,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1355,Z1355⟩,⟨(R u111 Z2226 111),Z5676,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R Z3074 u64 64),Z6768,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z707,(R (R Z4454 u32 32) u96 96),Z7599,Z707⟩,⟨Z1566,(R (R Z5125 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2491,Z5872,Z2491,Z2491⟩,⟨Z3422,(R (R Z6931 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3691,Z7143,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4799 u78 78) u91 91),(R (R Z7836 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5404 u90 90),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2729 53),Z6310,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z301,Z3877,Z7296,Z301⟩,⟨Z1177,(R Z4898 u78 78),Z1177,Z1177⟩,⟨Z2056,(R (R Z5605 u32 32) u96 96),Z2056,Z2056⟩,⟨(R u57 Z2927 57),(R Z6586 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4270 u90 90),(R (R Z7460 u64 64) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1420 u32 32),(R Z5001 u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2266,Z5732,Z2266,Z2266⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6813,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z762,Z4500,Z7662,Z762⟩,⟨(R u1 Z1663 1),Z5228,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2583,Z6010,Z2583,Z2583⟩,⟨Z3470,(R Z6978 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3729,Z7179,(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1954,Z1954⟩,⟨(R u53 Z2759 53),Z6374,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3986 u78 78) u90 90),(R (R Z7342 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1218,(R Z4926 u79 79),Z1218,Z1218⟩,⟨Z2081,(R (R Z5624 u32 32) u96 96),Z2081,Z2081⟩,⟨(R u57 Z2949 57),Z6666,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4328 u91 91),Z7490,(R u68 Z574 68)⟩,⟨Z1478,(R Z5026 u79 79),Z1478,Z1478⟩,⟨(R u111 (R u109 Z2325 109) 111),(R Z5779 u106 106),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z6873 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),Z4604,Z7703,(R u1 Z819 1)⟩,⟨Z1761,Z5264,Z1761,Z1761⟩,⟨Z2645,Z6102,Z2645,Z2645⟩,⟨Z3540,(R (R Z7030 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3789,Z7216,(R u68 Z173 68)⟩,⟨Z1113,(R Z4850 u78 78),Z1113,Z1113⟩,⟨(R Z2001 u47 47),(R (R Z5510 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2833 117),Z6450,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z387,(R Z4039 u78 78),(R (R Z7382 u64 64) u128 128),Z387⟩,⟨(R u121 Z1280 121),(R (R Z4954 u79 79) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2162 u46 46),(R (R Z5648 u32 32) u96 96),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3003 57),Z6733,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4429 u32 32) u96 96) u106 106),(R (R Z7560 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨Z1509,(R Z5053 u79 79),Z1509,Z1509⟩,⟨(R u111 (R u109 Z2438 109) 111),Z5841,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3355,Z6905,Z3355,Z3355⟩⟩,⟨⟨(R Z915 u90 90),Z4722,(R Z7759 u46 46),(R Z915 u90 90)⟩,⟨Z1817,Z5312,Z1817,Z1817⟩,⟨Z2672,Z6170,Z2672,Z2672⟩,⟨Z3579,(R (R Z7067 u64 64) u128 128),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z7073,(R u1 Z12 1)⟩,⟨Z935,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R Z7772 u46 46),Z935⟩,⟨(R u4 Z1828 4),(R Z5333 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2680,Z6190,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z186 1),Z3808,Z7229,(R u1 Z186 1)⟩,⟨(R Z1125 u118 118),(R Z4858 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u111 Z2008 111),(R (R Z5517 u32 32) u96 96),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2844 117),Z6470,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4061 u79 79) u91 91),(R (R Z7397 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1300,(R (R Z4963 u79 79) u91 91),Z1300,Z1300⟩,⟨Z2204,(R Z5653 u106 106),Z2204,Z2204⟩,⟨(R u57 Z3014 57),Z6740,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z658,(R (R Z4441 u32 32) u96 96),(R (R Z7577 u64 64) u128 128),Z658⟩,⟨Z1520,(R (R (R Z5075 u32 32) u90 90) u96 96),Z1520,Z1520⟩,⟨Z2472,Z5855,Z2472,Z2472⟩,⟨Z3375,(R Z6913 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7123,(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R (R (R Z4771 u32 32) u78 78) u96 96),Z7806,(R u4 Z984 4)⟩,⟨(R u68 Z1864 68),(R Z5369 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2713,Z6266,Z2713,Z2713⟩⟩,⟨⟨Z251,Z3859,(R (R Z7271 u64 64) u128 128),Z251⟩,⟨Z1161,(R Z4885 u78 78),Z1161,Z1161⟩,⟨Z2034,(R (R Z5592 u32 32) u96 96),Z2034,Z2034⟩,⟨(R (R Z2907 u118 118) u128 128),(R (R Z6529 u64 64) u128 128),(R (R Z2907 u118 118) u128 128),(R (R Z2907 u118 118) u128 128)⟩⟩,⟨⟨Z464,Z4174,(R (R Z7443 u64 64) u128 128),Z464⟩,⟨Z1394,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1394,Z1394⟩,⟨Z2239,Z5693,Z2239,Z2239⟩,⟨Z3093,(R (R Z6778 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z716,(R (R Z4462 u32 32) u96 96),Z7625,Z716⟩,⟨Z1571,Z5147,Z1571,Z1571⟩,⟨Z2507,Z5966,Z2507,Z2507⟩,⟨Z3430,Z6940,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3710,(R (R Z7157 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4811 u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1925,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1925,Z1925⟩,⟨(R u117 Z2744 117),Z6330,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3882,(R Z7303 u46 46),(R Z328 u79 79)⟩,⟨Z1182,(R Z4903 u78 78),Z1182,Z1182⟩,⟨Z2066,(R (R (R Z5611 u32 32) u96 96) u106 106),Z2066,Z2066⟩,⟨(R u121 Z2934 121),Z6610,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z546,(R Z4291 u90 90),Z7469,Z546⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5010 u79 79),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2278,Z5747,Z2278,Z2278⟩,⟨(R (R Z3182 u46 46) u64 64),Z6830,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4564 u106 106),(R (R Z7677 u64 64) u128 128),(R Z779 u32 32)⟩,⟨(R u65 Z1700 65),(R (R Z5238 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2606,Z6034,Z2606,Z2606⟩,⟨Z3493,(R (R Z6991 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3761,Z7190,(R u68 Z162 68)⟩,⟨Z1087,(R Z4838 u78 78),Z1087,Z1087⟩,⟨Z1963,(R (R Z5469 u91 91) u106 106),Z1963,Z1963⟩,⟨Z2806,(R (R Z6398 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7356,(R u68 Z361 68)⟩,⟨(R Z1232 u96 96),(R Z4934 u79 79),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2123 121),(R (R Z5636 u32 32) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4350 u91 91),(R (R Z7511 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1487,(R Z5038 u79 79),Z1487,Z1487⟩,⟨(R u109 Z2376 109),(R Z5785 u106 106),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R u111 Z3257 111),Z6884,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u65 Z851 65),Z4668,(R (R Z7722 u64 64) u128 128),(R u65 Z851 65)⟩,⟨Z1782,(R Z5276 u106 106),Z1782,Z1782⟩,⟨Z2659,Z6122,Z2659,Z2659⟩,⟨Z3548,Z7042,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R Z7078 u46 46),(R u1 Z16 1)⟩,⟨Z956,(R (R Z4742 u78 78) u79 79),(R Z7783 u46 46),Z956⟩,⟨(R u4 Z1836 4),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2691,Z6213,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z208 65),Z3828,Z7238,(R u65 Z208 65)⟩,⟨Z1129,(R (R Z4863 u78 78) u106 106),Z1129,Z1129⟩,⟨(R u111 Z2012 111),Z5521,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2848 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4072 u32 32) u79 79) u96 96),Z7418,(R u65 Z424 65)⟩,⟨Z1311,(R Z4967 u79 79),Z1311,Z1311⟩,⟨(R Z2215 u47 47),(R Z5663 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3028 121),Z6748,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z666,(R (R Z4445 u32 32) u96 96),Z7582,Z666⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5116 u32 32) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5860,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3384,Z6920,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z7131,(R u65 Z34 65)⟩,⟨(R u4 Z990 4),(R (R Z4785 u78 78) u90 90),Z7821,(R u4 Z990 4)⟩,⟨(R u53 Z1877 53),(R (R Z5378 u90 90) u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2717,(R Z6278 u46 46),Z2717,Z2717⟩⟩,⟨⟨(R Z275 u78 78),Z3864,(R (R Z7282 u64 64) u128 128),(R Z275 u78 78)⟩,⟨Z1165,(R Z4891 u78 78),Z1165,Z1165⟩,⟨Z2039,(R (R Z5596 u32 32) u96 96),Z2039,Z2039⟩,⟨(R u57 Z2914 57),Z6542,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4252,(R Z7449 u46 46),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1403,(R (R Z4992 u79 79) u106 106),Z1403,Z1403⟩,⟨Z2246,Z5699,Z2246,Z2246⟩,⟨(R Z3100 u128 128),Z6784,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z728 u47 47),(R (R Z4468 u32 32) u96 96),Z7635,(R Z728 u47 47)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5197 u90 90),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5982,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,(R (R Z6958 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3716,(R (R Z7166 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4823 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1946 u46 46),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2751 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3886,Z7321,(R Z333 u79 79)⟩,⟨Z1198,(R Z4918 u79 79),Z1198,Z1198⟩,⟨Z2072,(R (R (R Z5615 u32 32) u96 96) u106 106),Z2072,Z2072⟩,⟨(R u121 Z2942 121),Z6630,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4303 u90 90),(R Z7475 u46 46),(R u4 Z555 4)⟩,⟨Z1450,(R (R Z5015 u79 79) u106 106),Z1450,Z1450⟩,⟨(R Z2290 u106 106),(R Z5757 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3205 u118 118) u125 125) u128 128),(R (R Z6838 u64 64) u128 128),(R (R (R Z3205 u118 118) u125 125) u128 128),(R (R (R Z3205 u118 118) u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4572 u106 106),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1726,(R (R Z5244 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2610,Z6062,Z2610,Z2610⟩,⟨Z3503,(R Z7005 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3776,Z7195,(R u68 Z166 68)⟩,⟨Z1098,(R Z4843 u78 78),Z1098,Z1098⟩,⟨(R Z1973 u118 118),(R Z5489 u91 91),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u53 Z2810 53),Z6414,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4009 u78 78) u106 106),Z7362,(R u68 Z371 68)⟩,⟨(R u57 Z1239 57),(R (R Z4938 u79 79) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2140,(R (R Z5640 u32 32) u96 96),Z2140,Z2140⟩,⟨(R u121 Z2974 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4370 u32 32) u96 96),(R (R Z7521 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R Z1498 u125 125),(R Z5043 u79 79),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5804,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3333,Z6890,Z3333,Z3333⟩⟩,⟨⟨Z882,Z4686,(R (R Z7732 u64 64) u128 128),Z882⟩,⟨Z1796,Z5293,Z1796,Z1796⟩,⟨Z2665,Z6138,Z2665,Z2665⟩,⟨Z3564,Z7053,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R (R Z7094 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z968 u91 91),(R (R Z4747 u78 78) u79 79),(R (R (R Z7793 u46 46) u64 64) u128 128),(R Z968 u91 91)⟩,⟨(R u68 Z1851 68),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2697,(R (R Z6230 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z218 65),Z3833,Z7248,(R u65 Z218 65)⟩,⟨Z1137,(R (R Z4867 u78 78) u106 106),Z1137,Z1137⟩,⟨(R u111 Z2020 111),Z5535,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R Z2880 u64 64),Z6502,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4096 u79 79),Z7427,(R u65 Z431 65)⟩,⟨Z1347,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1347,Z1347⟩,⟨(R u111 Z2221 111),(R Z5670 u106 106),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3052,(R (R Z6763 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4450 u32 32) u96 96),Z7588,(R Z677 u46 46)⟩,⟨Z1553,(R (R Z5121 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u111 Z2485 111),Z5866,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3415,Z6926,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3684,Z7138,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4793 u78 78) u90 90),(R Z7828 u46 46),(R u68 Z1006 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5399 u90 90),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2724 53),Z6298,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3874,(R (R Z7292 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1174,(R Z4895 u78 78),Z1174,Z1174⟩,⟨Z2050,(R (R Z5601 u32 32) u96 96),Z2050,Z2050⟩,⟨(R u57 Z2920 57),Z6562,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z515,(R (R (R Z4264 u32 32) u90 90) u96 96),Z7455,Z515⟩,⟨(R Z1417 u32 32),(R Z4998 u79 79),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2256,(R Z5715 u106 106),Z2256,Z2256⟩,⟨(R Z3104 u128 128),(R (R Z6792 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z758,Z4488,(R (R Z7651 u64 64) u128 128),Z758⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5215 u91 91),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2576,Z5998,Z2576,Z2576⟩,⟨Z3465,Z6973,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3725,Z7176,(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1950 u46 46),(R (R (R Z5439 u32 32) u91 91) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2756 53),Z6362,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3922 u32 32) u96 96),Z7334,(R u4 Z340 4)⟩,⟨Z1209,(R Z4923 u79 79),Z1209,Z1209⟩,⟨Z2078,(R (R Z5621 u32 32) u96 96),Z2078,Z2078⟩,⟨Z2946,(R (R Z6650 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7484 u46 46),(R u4 Z563 4)⟩,⟨Z1474,(R (R Z5020 u79 79) u106 106),Z1474,Z1474⟩,⟨(R Z2294 u106 106),(R Z5775 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3211,(R (R Z6862 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4584 u106 106),(R (R Z7696 u64 64) u128 128),(R (R Z809 u79 79) u96 96)⟩,⟨Z1736,(R Z5258 u106 106),Z1736,Z1736⟩,⟨Z2634,(R Z6086 u46 46),Z2634,Z2634⟩,⟨Z3531,(R (R Z7021 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3784,(R (R Z7201 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1105,(R Z4847 u78 78),Z1105,Z1105⟩,⟨Z1977,(R Z5500 u91 91),Z1977,Z1977⟩,⟨(R u53 Z2820 53),Z6430,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4028 u78 78),(R (R Z7369 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u57 Z1254 57),(R (R Z4951 u79 79) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2158 u46 46),(R (R Z5645 u32 32) u96 96),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z3000 57),Z6725,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4424 u32 32) u96 96),(R Z7535 u46 46),(R Z621 u45 45)⟩,⟨Z1506,(R Z5047 u79 79),Z1506,Z1506⟩,⟨(R u111 Z2432 111),Z5815,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3351,Z6901,Z3351,Z3351⟩⟩,⟨⟨(R Z911 u90 90),Z4704,(R Z7750 u46 46),(R Z911 u90 90)⟩,⟨Z1814,Z5301,Z1814,Z1814⟩,⟨Z2669,(R Z6154 u46 46),Z2669,Z2669⟩,⟨Z3570,Z7059,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R (R Z7106 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R Z7799 u46 46),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),(R Z5359 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2706,Z6246,Z2706,Z2706⟩⟩,⟨⟨Z243,Z3840,Z7260,Z243⟩,⟨Z1156,(R Z4873 u78 78),Z1156,Z1156⟩,⟨Z2030,(R (R Z5587 u32 32) u96 96),Z2030,Z2030⟩,⟨Z2892,Z6514,Z2892,Z2892⟩⟩,⟨⟨Z453,(R Z4112 u79 79),(R (R Z7433 u64 64) u128 128),Z453⟩,⟨Z1358,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1358,Z1358⟩,⟨(R u111 Z2228 111),Z5679,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R Z3075 u64 64),Z6769,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z708,(R (R Z4456 u32 32) u96 96),(R Z7601 u46 46),Z708⟩,⟨Z1567,(R (R Z5126 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2493,Z5954,Z2493,Z2493⟩,⟨Z3424,Z6934,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3692,(R (R Z7144 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),(R Z5405 u90 90),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),Z6314,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z302,Z3878,Z7297,Z302⟩,⟨Z1178,(R Z4899 u78 78),Z1178,Z1178⟩,⟨Z2058,(R (R Z5606 u32 32) u96 96),Z2058,Z2058⟩,⟨(R u57 Z2929 57),Z6594,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4272 u90 90),Z7463,(R Z541 u79 79)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R Z5002 u79 79) u106 106),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2267,Z5733,Z2267,Z2267⟩,⟨Z3158,(R (R Z6817 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z765,(R Z4516 u106 106),(R Z7663 u46 46),Z765⟩,⟨(R u65 Z1689 65),Z5233,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,(R Z6014 u46 46),Z2585,Z2585⟩,⟨Z3471,(R (R Z6981 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,Z7182,(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1955,(R (R Z5454 u91 91) u106 106),Z1955,Z1955⟩,⟨(R u53 Z2760 53),Z6378,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3988 u78 78) u90 90),Z7344,(R u4 Z347 4)⟩,⟨Z1221,(R (R Z4927 u79 79) u106 106),Z1221,Z1221⟩,⟨Z2082,(R (R Z5632 u32 32) u96 96),Z2082,Z2082⟩,⟨(R u57 Z2950 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4330 u91 91) u106 106),Z7491,(R u68 Z577 68)⟩,⟨Z1479,(R Z5027 u79 79),Z1479,Z1479⟩,⟨(R u111 (R u109 Z2332 109) 111),(R Z5780 u106 106),(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6874 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4616,(R (R Z7704 u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R Z1762 u106 106),Z5266,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2646,Z6106,Z2646,Z2646⟩,⟨Z3543,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3791,Z7217,(R u68 Z174 68)⟩,⟨Z1114,(R Z4852 u78 78),Z1114,Z1114⟩,⟨(R Z2003 u47 47),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2834 117),Z6454,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4042 u78 78),(R Z7384 u46 46),(R u1 Z389 1)⟩,⟨Z1290,(R (R Z4955 u79 79) u91 91),Z1290,Z1290⟩,⟨Z2189,(R (R Z5649 u32 32) u96 96),Z2189,Z2189⟩,⟨(R u57 Z3010 57),Z6734,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z653,(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z7562 u46 46),Z653⟩,⟨Z1510,(R Z5054 u79 79),Z1510,Z1510⟩,⟨(R u111 (R u109 Z2439 109) 111),Z5842,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3357,Z6906,Z3357,Z3357⟩⟩,⟨⟨(R Z916 u90 90),(R (R Z4734 u78 78) u79 79),(R (R Z7762 u64 64) u128 128),(R Z916 u90 90)⟩,⟨Z1818,(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),Z1818,Z1818⟩,⟨Z2675,Z6174,Z2675,Z2675⟩,⟨Z3583,Z7069,Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3593,Z7074,(R u1 Z13 1)⟩,⟨Z938,(R (R Z4739 u78 78) u79 79),(R (R Z7775 u64 64) u128 128),Z938⟩,⟨(R u4 Z1831 4),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2681,Z6194,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z202 65),Z3823,Z7232,(R u65 Z202 65)⟩,⟨(R Z1126 u118 118),(R (R Z4859 u78 78) u106 106),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2009,(R (R Z5518 u32 32) u96 96),Z2009,Z2009⟩,⟨(R u117 Z2845 117),Z6474,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4069 u32 32) u79 79) u96 96),Z7402,(R u65 Z418 65)⟩,⟨Z1302,(R (R Z4964 u79 79) u91 91),Z1302,Z1302⟩,⟨(R Z2210 u47 47),Z5657,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3015 57),Z6742,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z660,(R (R Z4442 u32 32) u96 96),Z7578,Z660⟩,⟨Z1535,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1535,Z1535⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5856,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3376,(R (R Z6916 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,(R Z7124 u46 46),(R u65 Z31 65)⟩,⟨(R u4 Z986 4),(R Z4780 u78 78),(R Z7808 u46 46),(R u4 Z986 4)⟩,⟨Z1865,(R Z5372 u90 90),Z1865,Z1865⟩,⟨Z2714,Z6270,Z2714,Z2714⟩⟩,⟨⟨Z254,Z3860,(R Z7274 u46 46),Z254⟩,⟨Z1162,(R Z4888 u78 78),Z1162,Z1162⟩,⟨Z2035,(R (R Z5593 u32 32) u96 96),Z2035,Z2035⟩,⟨(R Z2908 u118 118),(R (R Z6530 u64 64) u128 128),(R Z2908 u118 118),(R Z2908 u118 118)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4192 u90 90),Z7444,(R (R Z487 u78 78) u90 90)⟩,⟨Z1396,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1396,Z1396⟩,⟨Z2242,Z5694,Z2242,Z2242⟩,⟨Z3094,Z6780,Z3094,Z3094⟩⟩,⟨⟨Z717,(R (R Z4464 u32 32) u96 96),(R (R Z7626 u64 64) u128 128),Z717⟩,⟨Z1572,Z5176,Z1572,Z1572⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5970,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3441,Z6941,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3712,(R Z7159 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4812 u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1931,(R Z5424 u91 91),Z1931,Z1931⟩,⟨(R u117 Z2745 117),(R Z6334 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3883,(R (R Z7306 u64 64) u128 128),(R Z329 u79 79)⟩,⟨Z1186,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1186,Z1186⟩,⟨Z2067,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2067,Z2067⟩,⟨(R u121 Z2936 121),(R Z6614 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4294 u90 90),(R Z7470 u46 46),(R u4 Z548 4)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5011 u79 79),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2285,Z5751,Z2285,Z2285⟩,⟨(R Z3183 u46 46),Z6831,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z780,(R Z4566 u106 106),Z7680,Z780⟩,⟨Z1706,(R (R Z5240 u32 32) u96 96),Z1706,Z1706⟩,⟨(R Z2607 u118 118),Z6038,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3495,(R Z6997 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3762,Z7191,(R u68 Z163 68)⟩,⟨Z1088,(R (R Z4839 u78 78) u106 106),Z1088,Z1088⟩,⟨Z1965,(R (R Z5472 u91 91) u106 106),Z1965,Z1965⟩,⟨(R u53 Z2807 53),Z6402,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4002 u78 78),Z7357,(R u68 Z365 68)⟩,⟨(R Z1233 u96 96),(R Z4935 u79 79),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5637 u32 32) u96 96),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2955 57),(R Z6694 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4354 u91 91),Z7512,(R u68 Z587 68)⟩,⟨(R Z1495 u125 125),(R Z5040 u79 79),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2377 109),(R Z5787 u106 106),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6885,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z859,Z4674,(R (R Z7726 u64 64) u128 128),Z859⟩,⟨Z1787,Z5281,Z1787,Z1787⟩,⟨Z2660,Z6126,Z2660,Z2660⟩,⟨Z3550,Z7048,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R (R Z7081 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R Z964 u91 91),(R (R Z4744 u78 78) u79 79),(R (R Z7786 u64 64) u128 128),(R Z964 u91 91)⟩,⟨(R u4 Z1837 4),(R (R (R Z5345 u32 32) u90 90) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2692,Z6214,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z212 65),Z3829,Z7239,(R u65 Z212 65)⟩,⟨Z1132,(R (R Z4864 u78 78) u106 106),Z1132,Z1132⟩,⟨Z2013,Z5525,Z2013,Z2013⟩,⟨Z2857,Z6494,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z427 65),(R Z4076 u79 79),(R (R Z7422 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1312,(R Z4968 u79 79),Z1312,Z1312⟩,⟨(R u111 Z2216 111),(R Z5665 u106 106),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z3036 121),Z6755,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z669,(R (R Z4446 u32 32) u96 96),(R Z7584 u46 46),Z669⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5117 u32 32) u96 96) u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2481 111),Z5861,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3385,Z6921,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3680,Z7132,Z35⟩,⟨(R u68 Z999 68),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R (R Z7822 u64 64) u128 128),(R u68 Z999 68)⟩,⟨(R u53 Z1881 53),(R Z5386 u90 90),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2718,Z6286,Z2718,Z2718⟩⟩,⟨⟨(R Z276 u78 78),Z3866,(R (R Z7286 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1166,(R Z4892 u78 78),Z1166,Z1166⟩,⟨Z2044,(R (R Z5597 u32 32) u96 96),Z2044,Z2044⟩,⟨(R u57 Z2916 57),Z6546,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z493,(R (R Z4254 u90 90) u91 91),(R (R Z7452 u64 64) u128 128),Z493⟩,⟨Z1404,(R Z4993 u79 79),Z1404,Z1404⟩,⟨Z2248,Z5701,Z2248,Z2248⟩,⟨(R Z3101 u128 128),Z6787,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z729 u47 47),Z4472,(R Z7639 u46 46),(R Z729 u47 47)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5204 u90 90),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5986,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3458,Z6961,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3718,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1947,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1947,Z1947⟩,⟨(R (R (R u117 Z2752 117) u118 118) u125 125),Z6350,(R (R (R u117 Z2752 117) u118 118) u125 125),(R (R (R u117 Z2752 117) u118 118) u125 125)⟩⟩,⟨⟨Z334,(R Z3894 u78 78),Z7323,Z334⟩,⟨(R Z1203 u32 32),(R Z4919 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2073,(R (R (R Z5616 u32 32) u96 96) u106 106),Z2073,Z2073⟩,⟨(R u121 Z2943 121),Z6634,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4306 u90 90),(R (R Z7478 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1469,(R (R Z5017 u79 79) u106 106),Z1469,Z1469⟩,⟨(R Z2291 u106 106),(R Z5758 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R (R Z3206 u118 118) u125 125) u128 128),(R Z6844 u46 46),(R (R (R Z3206 u118 118) u125 125) u128 128),(R (R (R Z3206 u118 118) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4574 u106 106),(R (R Z7687 u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨Z1729,(R (R Z5245 u32 32) u96 96),Z1729,Z1729⟩,⟨(R Z2611 u118 118),Z6074,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3505,(R (R Z7008 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3778,Z7196,(R u68 Z167 68)⟩,⟨Z1101,(R Z4844 u78 78),Z1101,Z1101⟩,⟨(R Z1974 u118 118),(R Z5490 u91 91),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u53 Z2817 53),Z6418,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4011 u78 78) u106 106),Z7364,(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z4939 u32 32) u79 79) u90 90) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,(R (R Z5642 u32 32) u96 96),Z2145,Z2145⟩,⟨(R u121 Z2977 121),Z6715,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z595,Z4406,Z7522,Z595⟩,⟨(R Z1499 u125 125),(R Z5044 u79 79),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z5806,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3337,Z6892,Z3337,Z3337⟩⟩,⟨⟨Z885,Z4690,(R (R Z7740 u64 64) u128 128),Z885⟩,⟨Z1802,Z5294,Z1802,Z1802⟩,⟨Z2666,Z6142,Z2666,Z2666⟩,⟨Z3566,Z7056,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,Z7096,(R u65 Z22 65)⟩,⟨(R Z969 u91 91),(R (R Z4748 u78 78) u79 79),(R (R Z7796 u64 64) u128 128),(R Z969 u91 91)⟩,⟨(R u68 Z1853 68),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2699,Z6234,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z219 65),Z3835,(R Z7253 u46 46),(R u65 Z219 65)⟩,⟨Z1146,(R Z4870 u78 78),Z1146,Z1146⟩,⟨(R u111 Z2021 111),(R Z5544 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2881 u64 64),Z6506,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z436,(R Z4100 u79 79),Z7428,Z436⟩,⟨Z1348,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1348,Z1348⟩,⟨(R u111 Z2222 111),(R Z5671 u106 106),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3072,Z6764,Z3072,Z3072⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4452 u32 32) u96 96),(R Z7593 u46 46),(R Z678 u46 46)⟩,⟨Z1564,(R (R Z5122 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u111 Z2487 111),Z5867,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3417,Z6927,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3686,Z7139,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4796 u78 78) u90 90),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),(R Z5402 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2725 53),Z6302,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z281,Z3875,Z7294,Z281⟩,⟨Z1175,(R Z4896 u78 78),Z1175,Z1175⟩,⟨Z2052,(R (R Z5603 u32 32) u96 96),Z2052,Z2052⟩,⟨(R u57 Z2921 57),(R (R Z6566 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z517,(R Z4266 u90 90),Z7456,Z517⟩,⟨Z1418,(R Z4999 u79 79),Z1418,Z1418⟩,⟨Z2258,(R Z5716 u106 106),Z2258,Z2258⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6798,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z759,Z4494,(R Z7656 u46 46),Z759⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5220 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2581,Z6002,Z2581,Z2581⟩,⟨Z3467,Z6976,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3726,Z7177,(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1951,Z1951⟩,⟨(R u53 Z2757 53),Z6366,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z3976 u78 78) u79 79),Z7337,(R u4 Z341 4)⟩,⟨Z1211,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1211,Z1211⟩,⟨Z2079,(R (R Z5622 u32 32) u96 96),Z2079,Z2079⟩,⟨(R u57 Z2947 57),Z6654,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4322 u91 91),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1475,(R Z5022 u79 79),Z1475,Z1475⟩,⟨(R u111 (R u109 Z2322 109) 111),(R Z5776 u106 106),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6865 u46 46),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4596,Z7699,(R (R Z810 u78 78) u96 96)⟩,⟨Z1741,Z5261,Z1741,Z1741⟩,⟨Z2635,Z6094,Z2635,Z2635⟩,⟨Z3534,(R Z7023 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3786,Z7202,(R u68 Z171 68)⟩,⟨Z1108,(R Z4848 u78 78),Z1108,Z1108⟩,⟨Z1984,(R Z5508 u91 91),Z1984,Z1984⟩,⟨(R u53 Z2821 53),Z6442,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4032 u78 78),Z7371,(R u68 Z379 68)⟩,⟨Z1256,(R (R Z4952 u79 79) u91 91),Z1256,Z1256⟩,⟨(R Z2159 u46 46),(R (R Z5646 u32 32) u96 96),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3001 57),(R (R Z6730 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4425 u32 32) u96 96),Z7537,(R u109 Z644 109)⟩,⟨Z1507,(R Z5048 u79 79),Z1507,Z1507⟩,⟨(R u111 Z2433 111),Z5838,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3352,Z6902,Z3352,Z3352⟩⟩,⟨⟨Z913,Z4708,(R (R Z7753 u64 64) u128 128),Z913⟩,⟨Z1815,Z5305,Z1815,Z1815⟩,⟨Z2670,Z6162,Z2670,Z2670⟩,⟨Z3575,Z7062,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R Z7114 u46 46),(R u65 Z27 65)⟩,⟨(R u4 Z978 4),(R Z4756 u78 78),Z7801,(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),(R Z5362 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2707,Z6250,Z2707,Z2707⟩⟩,⟨⟨Z248,Z3841,(R Z7261 u46 46),Z248⟩,⟨Z1157,(R Z4874 u78 78),Z1157,Z1157⟩,⟨Z2031,(R (R (R Z5588 u32 32) u96 96) u106 106),Z2031,Z2031⟩,⟨Z2895,Z6515,Z2895,Z2895⟩⟩,⟨⟨Z459,(R Z4120 u79 79),Z7435,Z459⟩,⟨Z1363,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1363,Z1363⟩,⟨(R u111 Z2232 111),Z5687,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3086,Z6770,Z3086,Z3086⟩⟩,⟨⟨Z710,(R (R Z4457 u32 32) u96 96),(R (R Z7604 u64 64) u128 128),Z710⟩,⟨Z1568,Z5134,Z1568,Z1568⟩,⟨Z2495,Z5957,Z2495,Z2495⟩,⟨Z3425,Z6935,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3696,(R Z7148 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4803 u78 78) u91 91) u106 106),(R (R Z7842 u64 64) u128 128),(R u68 Z1015 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5408 u90 90),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2735 53),Z6318,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z303,Z3879,Z7298,Z303⟩,⟨Z1179,(R Z4900 u78 78),Z1179,Z1179⟩,⟨Z2059,(R (R Z5607 u32 32) u96 96),Z2059,Z2059⟩,⟨(R u121 Z2930 121),(R (R Z6598 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4274 u90 90) u106 106),(R Z7464 u46 46),(R Z543 u91 91)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R Z5005 u79 79),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨Z2268,Z5734,Z2268,Z2268⟩,⟨(R (R Z3179 u46 46) u64 64),Z6823,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z767,Z4528,(R (R Z7666 u64 64) u128 128),Z767⟩,⟨(R u65 Z1692 65),(R (R Z5235 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2600,Z6022,Z2600,Z2600⟩,⟨Z3472,Z6982,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3758,Z7183,(R u68 Z159 68)⟩,⟨Z1076,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1076,Z1076⟩,⟨Z1957,(R Z5457 u91 91),Z1957,Z1957⟩,⟨(R u53 Z2761 53),Z6382,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7349 u46 46),(R u4 Z351 4)⟩,⟨Z1224,(R Z4928 u79 79),Z1224,Z1224⟩,⟨(R u57 Z2086 57),(R (R Z5633 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2951 57),(R Z6674 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4334 u91 91),Z7492,(R u68 Z580 68)⟩,⟨Z1481,(R Z5028 u79 79),Z1481,Z1481⟩,⟨(R u111 (R u109 Z2334 109) 111),(R Z5782 u106 106),(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R Z3237 u47 47),(R (R Z6877 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z843 65),Z4620,(R Z7708 u46 46),(R u65 Z843 65)⟩,⟨(R Z1763 u106 106),(R Z5270 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2648,Z6110,Z2648,Z2648⟩,⟨Z3545,(R (R Z7036 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z175,Z3799,Z7220,Z175⟩,⟨Z1116,(R Z4854 u78 78),Z1116,Z1116⟩,⟨Z2004,(R (R Z5512 u32 32) u96 96),Z2004,Z2004⟩,⟨(R u117 Z2835 117),Z6458,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4044 u78 78),(R (R Z7387 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1291,(R (R (R Z4956 u79 79) u91 91) u106 106),Z1291,Z1291⟩,⟨Z2191,(R (R Z5650 u32 32) u96 96),Z2191,Z2191⟩,⟨(R u57 Z3011 57),Z6736,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z654,(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R (R Z7563 u46 46) u64 64) u128 128),Z654⟩,⟨Z1517,(R Z5055 u79 79),Z1517,Z1517⟩,⟨(R u111 (R u109 Z2441 109) 111),Z5843,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3359,Z6907,Z3359,Z3359⟩⟩,⟨⟨Z917,(R (R (R Z4735 u78 78) u79 79) u90 90),(R Z7764 u46 46),Z917⟩,⟨(R u4 Z1822 4),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2677,Z6178,Z2677,Z2677⟩,⟨Z3585,Z7070,Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33373 ok33373)
