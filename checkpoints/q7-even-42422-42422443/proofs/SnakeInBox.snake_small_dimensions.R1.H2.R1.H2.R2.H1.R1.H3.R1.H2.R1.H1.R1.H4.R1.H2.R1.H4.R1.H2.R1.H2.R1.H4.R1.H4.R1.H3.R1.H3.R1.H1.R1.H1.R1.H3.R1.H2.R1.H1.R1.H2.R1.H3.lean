import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s39881 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162383) (lf 90117) (lf 90117)) (node (lf 6509830175) (lf 1144026464464650316) (lf 6509830175) (lf 6509830175)) (node (lf 8389107771) (lf 9298167914032467279916) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825607806998102042) (lf 5903633721598635327502) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 1384593) (lf 3473723) (lf 1384593) (lf 1384593)) (node (lf 12416524453) (lf 98967723868206) (lf 12416524453) (lf 12416524453)) (node (lf 13356277955) (lf 927840487338524724) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 5903651740395191353366) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456909) (lf 3342697) (lf 11879456909) (lf 11879456909)) (node (lf 131403519221927) (lf 13825343566) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893214411) (lf 9298122885732774887482) (lf 13893214411) (lf 13893214411)) (node (lf 7584210991) (lf 6493992592248802672672) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780631) (lf 15033475168) (lf 10805780631) (lf 10805780631)) (node (lf 101716973625493) (lf 9371873817837565493278) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 1144040757645852762) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 855780692532379696) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1204359) (lf 3293463) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 8926396506) (lf 11476983971) (lf 11476983971)) (node (lf 138551150198956) (lf 1008901980485500974) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825498701911) (lf 6493974567954688507918) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 13624270987) (lf 3293509) (lf 13624270987) (lf 13624270987)) (node (lf 11611234443) (lf 112162266251316) (lf 11611234443) (lf 11611234443)) (node (lf 117111747322053) (lf 9298167918430513791028) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642313) (lf 8560009908611962896406) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 3288719405) (lf 14362280022) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 963883577471844430) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171696) (lf 846764697184600096) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 102815008776339) (lf 1134993976442454046) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730989123407855638) (lf 1134993975838441502) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 846761398985261082) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056379) (lf 1153029269094957112) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1613957) (lf 3326245) (lf 1613957) (lf 1613957)) (node (lf 12148121765) (lf 1144052852743716988) (lf 12148121765) (lf 12148121765)) (node (lf 69823216705591) (lf 954858786567913518) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664186910) (lf 7969822180245194080270) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 918828891648401540) (lf 3424599) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460059301) (lf 737334) (lf 103915460059301) (lf 103915460059301)) (node (lf 118211393151171) (lf 113257751363638) (lf 118211393151171) (lf 118211393151171)) (node (lf 811051) (lf 7969849206241004863510) (lf 811051) (lf 811051))) (node (node (lf 954846693886673028) (lf 3359103) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97318323159184) (lf 138553901154406) (lf 97318323159184) (lf 97318323159184)) (node (lf 15101190289) (lf 963886876543598676) (lf 15101190289) (lf 15101190289)) (node (lf 2007219) (lf 1153022670682914852) (lf 2007219) (lf 2007219))) (node (node (lf 52229017165839) (lf 95666572296238) (lf 52229017165839) (lf 52229017165839)) (node (lf 94300641405253634983526424) (lf 9297969755648862617644) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9076770979996205891734) (lf 972878681226281016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304358953151) (lf 891817186132803646) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 204817) (lf 3260721) (lf 204817) (lf 204817)) (node (lf 1384489) (lf 139648580960286) (lf 1384489) (lf 1384489)) (node (lf 4228358193) (lf 1144009971320422446) (lf 4228358193) (lf 4228358193)) (node (lf 811043) (lf 5903651739295679725588) (lf 811043) (lf 811043))) (node (node (lf 7600770206283894702214) (lf 3211615) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707709976289488437388) (lf 138550948364346) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512069) (lf 7516930102) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 6936768489915630878746) (lf 8389533805) (lf 8389533805))) (node (node (lf 7895918115861830975622) (lf 11678048302) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286613) (lf 6862999530218191224862) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916739) (lf 1144031961552732246) (lf 14295916739) (lf 14295916739)) (node (lf 16980549845) (lf 1153040263003439142) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014166282391) (lf 8926462006) (lf 105014166282391) (lf 105014166282391)) (node (lf 105016045559987) (lf 9298086849239174463532) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311441764505) (lf 1153003977374351372) (lf 119311441764505) (lf 119311441764505)) (lf 3293443)))) (node (node (node (node (lf 548871) (lf 3293455) (lf 548871) (lf 548871)) (node (lf 123705863954585) (lf 116557158760532) (lf 123705863954585) (lf 123705863954585)) (node (lf 4094074925) (lf 1135001672419770412) (lf 4094074925) (lf 4094074925)) (node (lf 6107603021) (lf 6936651389728249266190) (lf 6107603021) (lf 6107603021))) (node (node (lf 1646761) (lf 3277117) (lf 1646761) (lf 1646761)) (node (lf 15637881001) (lf 113261375242286) (lf 15637881001) (lf 15637881001)) (node (lf 14161600707) (lf 9298113875234985246772) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 7231817313704694988822) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1450129) (lf 3539307) (lf 1450129) (lf 1450129)) (node (lf 96218744414351) (lf 117661971955796) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893197963) (lf 1008908578629353530) (lf 13893197963) (lf 13893197963)) (node (lf 8523735119) (lf 6789194540624220913696) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416393365) (lf 917509) (lf 12416393365) (lf 12416393365)) (node (lf 6936804533563976614036) (lf 8265105202209998159902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 1135030259722092640) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543863466164312) (lf 1153030368069730352) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1335443) (lf 3244315) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 8053800967) (lf 1351717) (lf 1351717)) (node (lf 4228341815) (lf 1135002771930923054) (lf 4228341815) (lf 4228341815)) (node (lf 69825498701855) (lf 7231844330904412749838) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (node (lf 12550758563) (lf 12080332852) (lf 12550758563) (lf 12550758563)) (node (lf 7822338331541218279556) (lf 1144013269855240244) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282196226605859799080) (lf 6936768487716607623190) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703087) (lf 15435874394) (lf 7583703087) (lf 7583703087)) (node (lf 12322920488879339945998) (lf 113257751461966) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 958563) (lf 1153025968949411872) (lf 958563) (lf 958563))) (node (node (lf 102265185853586) (lf 954857687928700972) (lf 102265185853586) (lf 102265185853586)) (node (lf 3825655861) (lf 7822203208151649861676) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215052822) (lf 846767996055027750) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224653501) (lf 972878680890736696) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 581639) (lf 3260711) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 10603642910) (lf 56628003266595) (lf 56628003266595)) (node (lf 69823216672815) (lf 963865985285799982) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338137) (lf 1153024868229808142) (lf 6510338137) (lf 6510338137))) (node (node (lf 81604190059559036492267526) (lf 3211609) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318390243469) (lf 983094) (lf 97318390243469) (lf 97318390243469)) (node (lf 7896134315035445444742) (lf 116555749425206) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 1153040261929697302) (lf 1958125) (lf 1958125))) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 17046683760) (lf 3959873587) (lf 3959873587)) (node (lf 1008919579920498832) (lf 116555749474388) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2056403) (lf 6789194543922755797030) (lf 2056403) (lf 2056403))) (node (node (lf 52228882915351) (lf 954862082686615559) (lf 52228882915351) (lf 52228882915351)) (node (lf 101716906541208) (lf 963864884029079596) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287348821) (lf 855787289937690684) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445881521099734106302) (lf 140750239809598) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 598041) (lf 3424565) (lf 598041) (lf 598041)) (node (lf 7046766631) (lf 102266124582956) (lf 7046766631) (lf 7046766631)) (node (lf 4228259873) (lf 963869282075590708) (lf 4228259873) (lf 4228259873)) (node (lf 16443580581) (lf 6936696429023057936404) (lf 16443580581) (lf 16443580581))) (node (node (lf 1187857) (lf 3490145) (lf 1187857) (lf 1187857)) (node (lf 34637904994319) (lf 13690945612) (lf 34637904994319) (lf 34637904994319)) (node (lf 1646789) (lf 1135033558256894006) (lf 1646789) (lf 1646789)) (node (lf 8389500973) (lf 6936804518712649908250) (lf 8389500973) (lf 8389500973))) (node (node (lf 1253401) (lf 442375) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 927828389891850270) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 963886882651390098) (lf 1035945570093285462) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16443416757) (lf 7010591507102250238000) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014032031887) (lf 138546787041287) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399583387) (lf 954857687056285740) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622493337) (lf 6936768482219049484300) (lf 123709622493337) (lf 123709622493337)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 3227925) (lf 286739) (lf 286739)) (node (lf 123156108132496) (lf 116557159006292) (lf 123156108132496) (lf 123156108132496)) (node (lf 11658900734477227950124) (lf 810743596478529582) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 8389402709) (lf 8559964868217642598414) (lf 8389402709) (lf 8389402709))) (node (node (lf 1812045835) (lf 3440961) (lf 1812045835) (lf 1812045835)) (node (lf 3959791659) (lf 123156980039726) (lf 3959791659) (lf 3959791659)) (node (lf 46734412161093) (lf 963869283820683316) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365787996358) (lf 1153006177068728342) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1812127763) (lf 3441009) (lf 1812127763) (lf 1812127763)) (node (lf 131404458745999) (lf 14227996756) (lf 131404458745999) (lf 131404458745999)) (node (lf 12249124496039062568972) (lf 1135009369001230394) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911055) (lf 792721501656055840) (lf 16040911055) (lf 16040911055))) (node (node (lf 14564139161) (lf 1089656) (lf 14564139161) (lf 14564139161)) (node (lf 9002857884217955877012) (lf 9371909846634584522782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 138546787582064) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496543862660726840) (lf 1153049059767681072) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1089541) (lf 3244321) (lf 1089541) (lf 1089541)) (node (lf 10773132750418740527108) (lf 126451891093511) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4228309039) (lf 837765196256067630) (lf 4228309039) (lf 4228309039)) (node (lf 69825364451407) (lf 1153011674090078222) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9887797121270128132100) (lf 3391821) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538393350181) (lf 12080578612) (lf 33538393350181) (lf 33538393350181)) (node (lf 56630687948871) (lf 954865381221548086) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 6936804516513626652694) (lf 893027) (lf 893027))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7583703057) (lf 17046683738) (lf 7583703057) (lf 7583703057)) (node (lf 13893165199) (lf 1035941171509903438) (lf 13893165199) (lf 13893165199)) (node (lf 974931) (lf 1153040262600785952) (lf 974931) (lf 974931))) (node (node (lf 18144022454295) (lf 810743599364210734) (lf 18144022454295) (lf 18144022454295)) (node (lf 3825655833) (lf 783720900679024684) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415303) (lf 855780692867924016) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606910140) (lf 1153049060304551992) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1630343) (lf 3391789) (lf 1630343) (lf 1630343)) (node (lf 88859811120682653817520134) (lf 116558836432926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866527) (lf 95665028546606) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457315872) (lf 1153030365788028942) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 81605370723245044522893318) (lf 3342681) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103915460010125) (lf 113262180548666) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466157489704943750) (lf 1008923970718318646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056431) (lf 6493974574551758274586) (lf 2056431) (lf 2056431))) (node (node (lf 84023517438318590189256710) (lf 8926461959) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550840499) (lf 774706000950558750) (lf 12550840499) (lf 12550840499)) (node (lf 123158994157712) (lf 1035944470581657684) (lf 123158994157712) (lf 123158994157712)) (node (lf 2007157) (lf 1153018272770555942) (lf 2007157) (lf 2007157))) (node (node (lf 34636696838159) (lf 98964972961844) (lf 34636696838159) (lf 34636696838159)) (node (lf 33539064487963) (lf 94566053494828) (lf 33539064487963) (lf 33539064487963)) (node (lf 66526426865737) (lf 103360737558588) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304359002337) (lf 1153040265150922822) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1253511) (lf 3408183) (lf 1253511) (lf 1253511)) (node (lf 3825606697) (lf 117659287601196) (lf 3825606697) (lf 3825606697)) (node (lf 3825606689) (lf 7527109350565335220276) (lf 3825606689) (lf 3825606689)) (node (lf 134156258181316) (lf 792714904586289172) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 2214731789) (lf 3424615) (lf 2214731789) (lf 2214731789)) (node (lf 91277957943850287122169894) (lf 13691191372) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1908937) (lf 138546787582006) (lf 1908937) (lf 1908937)) (node (lf 1941677) (lf 1153022670011826202) (lf 1941677) (lf 1941677))) (node (node (lf 5972893719) (lf 13825531982) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447603) (lf 86869472100382) (lf 103916265447603) (lf 103916265447603)) (node (lf 5704933397) (lf 1135024762163953750) (lf 5704933397) (lf 5704933397)) (node (lf 8121147479) (lf 7010609521500759752752) (lf 8121147479) (lf 8121147479))) (node (node (lf 855771900802187414) (lf 102262634921991) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9224227824150620029098) (lf 963864886311043116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 977398781112287384) (lf 1153022669072302092) (lf 977398781112287384) (lf 977398781112287384)) (lf 3260681)))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 1144030862511161428) (lf 2617548835) (lf 2617548835)) (node (lf 139100905971885) (lf 927837185984872494) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690034767) (lf 7010456380421731205134) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 11476770955) (lf 3539267) (lf 11476770955) (lf 11476770955)) (node (lf 3959775243) (lf 138550143057966) (lf 3959775243) (lf 3959775243)) (node (lf 11953868503918762827780) (lf 98964100300852) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1108016365720617126) (lf 7010483406417541988374) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651726) (lf 14362034262) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906480325) (lf 112157702963276) (lf 15906480325) (lf 15906480325)) (node (lf 16040714415) (lf 7969822190140798730272) (lf 16040714415) (lf 16040714415))) (node (node (lf 10404224882845061103626) (lf 16912449543) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 31339772698647) (lf 1144001175227154462) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775721043) (lf 846754801915494414) (lf 52232775721043) (lf 52232775721043)) (node (lf 1007707) (lf 1153024871048380472) (lf 1007707) (lf 1007707)))) (node (node (node (lf 565253) (lf 3195173) (lf 565253) (lf 565253)) (node (lf 12148056227) (lf 139646903238768) (lf 12148056227) (lf 12148056227)) (node (lf 8523341871) (lf 927837188266770478) (lf 8523341871) (lf 8523341871)) (node (lf 52232641437727) (lf 7010555459613533536270) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 774698310208405636) (lf 3440975) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90673421238059478307651620) (lf 13690830902) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821735768226848774) (lf 1135009369000722486) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909411) (lf 828744801116946454) (lf 909411) (lf 909411))) (node (node (lf 117108257235091) (lf 3416479) (lf 117108257235091) (lf 117108257235091)) (node (lf 797232803100295312) (lf 138553498501216) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 13893214409) (lf 1144027563506401358) (lf 13893214409) (lf 13893214409)) (node (lf 111830139851395718072385586) (lf 6789194542823244169252) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18144022421519) (lf 963865986829303854) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120639541) (lf 6862999537914772619308) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 140749300523056) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902529086) (lf 972880879913992252) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 139269) (lf 3408175) (lf 139269) (lf 139269)) (node (lf 8486285992611741450374) (lf 126454441230366) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 139650796044446) (lf 9298194936729743179822) (lf 139650796044446) (lf 139650796044446)) (node (lf 17248821409) (lf 1153049057485979662) (lf 17248821409) (lf 17248821409))) (node (node (lf 113810124955787) (lf 3473755) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707709976289488486564) (lf 123157785346106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028807) (lf 1135024762163740726) (lf 7047028807) (lf 7047028807)) (node (lf 2056363) (lf 7969714100451206758426) (lf 2056363) (lf 2056363))) (node (node (lf 118207768879251) (lf 10604306462) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824083) (lf 9371720695450234617886) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1144030862041350228) (lf 6107619411) (lf 6107619411)) (node (lf 8389566549) (lf 1153024869840420902) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357615255) (lf 102263507337270) (lf 88521357615255) (lf 88521357615255)) (node (lf 94905178124558541550665754) (lf 837764096744439852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103972048137830297584074776) (lf 118753900347480) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17249059040) (lf 140753058463838) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 1253509) (lf 3309881) (lf 1253509) (lf 1253509)) (node (lf 11879653543) (lf 11543642156) (lf 11879653543) (lf 11879653543)) (node (lf 1441185969377509408) (lf 9297996781644673400884) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 134156257886372) (lf 1153022669609173012) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 10805715087) (lf 3211625) (lf 10805715087) (lf 10805715087)) (node (lf 105015240155307) (lf 117661569302606) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107537483) (lf 7896161328929044070458) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 1153025968546758682) (lf 1957999) (lf 1957999))) (node (node (lf 3825475609) (lf 14228185172) (lf 3825475609) (lf 3825475609)) (node (lf 103915996995733) (lf 837756399626174494) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972254741) (lf 1144037459110920282) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 846773493277622320) (lf 8523800631) (lf 8523800631))) (node (node (lf 1318945) (lf 112159112249420) (lf 1318945) (lf 1318945)) (node (lf 9224227823600260169882) (lf 94565516918828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087627) (lf 6493920524759159963662) (lf 6376087627) (lf 6376087627)) (lf 3195149))))) (node (node (node (node (node (lf 155653) (lf 3211535) (lf 155653) (lf 155653)) (node (lf 6509830169) (lf 113258624057422) (lf 6509830169) (lf 6509830169)) (node (lf 33539064504365) (lf 1035922479812231212) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510305365) (lf 6124994650483552600078) (lf 6510305365) (lf 6510305365))) (node (node (lf 1646737) (lf 3506491) (lf 1646737) (lf 1646737)) (node (lf 15637749925) (lf 11677384750) (lf 15637749925) (lf 15637749925)) (node (lf 13624713411) (lf 7896161325630509187124) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 6493947550754970746902) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1187981) (lf 3359083) (lf 1187981) (lf 1187981)) (node (lf 105015240155279) (lf 13825409102) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980291) (lf 1008908577555562554) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 1153011675298037792) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393367) (lf 15033491552) (lf 12416393367) (lf 12416393367)) (node (lf 134702591025317) (lf 954849988461625374) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 138546787516506) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783959) (lf 1153025970023153712) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1204363) (lf 3326231) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 7516930055) (lf 12013854883) (lf 12013854883)) (node (lf 1135011022429913260) (lf 1035923578652377134) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690001951) (lf 6789122473134578204686) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 11476885643) (lf 3342661) (lf 11476885643) (lf 11476885643)) (node (lf 11745452195) (lf 113261777895476) (lf 11745452195) (lf 11745452195)) (node (lf 13758963909) (lf 1035926877858742324) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642281) (lf 1153009475603660822) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161207443) (lf 3375481) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688749) (lf 138552827412566) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232104501263) (lf 9298122896727891165262) (lf 52232104501263) (lf 52232104501263)) (node (lf 1657386792662138928) (lf 1153024869437767712) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 102815008776331) (lf 783720902088310828) (lf 102815008776331) (lf 102815008776331)) (node (lf 93696104730989123407757334) (lf 1144001175227400222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232641372183) (lf 792721501991600160) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072701) (lf 7969885253729721565240) (lf 2072701) (lf 2072701)))) (node (node (node (lf 122887) (lf 3162407) (lf 122887) (lf 122887)) (node (lf 6641602578041397330052) (lf 94568603549726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 34638576082975) (lf 9298113871936450363438) (lf 34638576082975) (lf 34638576082975)) (node (lf 105785658228184424664121374) (lf 828740403070435342) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1171471) (lf 3473751) (lf 1171471) (lf 1171471)) (node (lf 95119232770189) (lf 15033172022) (lf 95119232770189) (lf 95119232770189)) (node (lf 127007486173379) (lf 1135020364117164086) (lf 127007486173379) (lf 127007486173379)) (node (lf 1007659) (lf 855766398881218582) (lf 1007659) (lf 1007659))) (node (node (lf 7822230218758660702340) (lf 3383707) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 139653412798566) (lf 1466419) (lf 1466419)) (node (lf 15101173961) (lf 9298122900026426048596) (lf 15101173961) (lf 15101173961)) (node (lf 2056439) (lf 1153024869706203172) (lf 2056439) (lf 2056439))) (node (node (lf 52231030448159) (lf 1135002772535476270) (lf 52231030448159) (lf 52231030448159)) (node (lf 101716906541208) (lf 918828887084285996) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108004270018969750) (lf 101161714303032) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304358887615) (lf 1153030369009254462) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 335889) (lf 3309873) (lf 335889) (lf 335889)) (node (lf 2751782949) (lf 95669054717996) (lf 2751782949) (lf 2751782949)) (node (lf 4228358177) (lf 837768490630168628) (lf 4228358177) (lf 4228358177)) (node (lf 15906709701) (lf 6789095454835348815892) (lf 15906709701) (lf 15906709701))) (node (node (lf 7600842263877932630150) (lf 3244383) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1433647) (lf 139650460008506) (lf 1433647) (lf 1433647)) (node (lf 1646791) (lf 8053801014) (lf 1646791) (lf 1646791)) (node (lf 7584194637) (lf 7010555466210603302938) (lf 7584194637) (lf 7584194637))) (node (node (lf 963853893275631750) (lf 12080685108) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339638464533) (lf 810734802398773278) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 1008923971792142422) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 140748629196838) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282383) (lf 8053506055) (lf 105014166282383) (lf 105014166282383)) (node (lf 105016045559979) (lf 7896161321232462676012) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709622509769) (lf 1153009474932572172) (lf 123709622509769) (lf 123709622509769)) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 3326223) (lf 155659) (lf 155659)) (node (lf 88521290481808) (lf 1008922873689800788) (lf 88521290481808) (lf 88521290481808)) (node (lf 8389107765) (lf 1135001672419835948) (lf 8389107765) (lf 8389107765)) (node (lf 8389353557) (lf 7010438366023221690382) (lf 8389353557) (lf 8389353557))) (node (node (lf 7379454317793767374980) (lf 3350935) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8560118009301034123428) (lf 116559910174766) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14161633475) (lf 9371900851529957670964) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 7305604289999667413014) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 105015105904783) (lf 14227816532) (lf 105015105904783) (lf 105015105904783)) (node (lf 1679437) (lf 9298167921729048674362) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 6936768493214165762080) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563877013) (lf 1089648) (lf 14563877013) (lf 14563877013)) (node (lf 9002857885867424759972) (lf 8486466131094915432478) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098997070630109380) (lf 9372081019704308629600) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13872496543863466164280) (lf 972874282844225584) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597587) (lf 3277083) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 139646903238746) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 1144009971319881774) (lf 4228341807) (lf 4228341807)) (node (lf 52232909938767) (lf 720654012013346830) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 9887652990688889487364) (lf 3260743) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550758539) (lf 123157382692916) (lf 12550758539) (lf 12550758539)) (node (lf 1630279) (lf 1135006070466347060) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 7010555464011580047382) (lf 15638257833) (lf 15638257833))) (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (node (lf 3288702993) (lf 917594) (lf 3288702993) (lf 3288702993)) (node (lf 13893198023) (lf 1135020364117262414) (lf 13893198023) (lf 13893198023)) (node (lf 958547) (lf 1153029267484344352) (lf 958547) (lf 958547))) (node (node (lf 102265185853578) (lf 94565516541957) (lf 102265185853578) (lf 102265185853578)) (node (lf 31339772813353) (lf 7895990184446622285868) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038389123694614) (lf 828759095103651888) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153060609606975724) (lf 8560262128882793775160) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1171591) (lf 3309863) (lf 1171591) (lf 1171591)) (node (lf 56628540203047) (lf 102265185058846) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216672799) (lf 963865985822670894) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510338081) (lf 855762000834707470) (lf 6510338081) (lf 6510338081))) (node (node (lf 81605370651179753903570950) (lf 3227993) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915728511117) (lf 16912449590) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486430125394151096454) (lf 116556286296118) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056429) (lf 1044917583902130198) (lf 2056429) (lf 2056429))) (node (node (lf 30238650327059) (lf 3506559) (lf 30238650327059) (lf 30238650327059)) (node (lf 3691405347) (lf 16912449656) (lf 3691405347) (lf 3691405347)) (node (lf 113263389507728) (lf 1135023662652145748) (lf 113263389507728) (lf 113263389507728)) (node (lf 2056371) (lf 6936768496512700645414) (lf 2056371) (lf 2056371))) (node (node (lf 34636696870927) (lf 98964972716084) (lf 34636696870927) (lf 34636696870927)) (node (lf 12416516248) (lf 94564040228908) (lf 12416516248) (lf 12416516248)) (node (lf 66526426882133) (lf 882808887701962812) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153061709118619838) (lf 1153030369411907652) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 598057) (lf 3473717) (lf 598057) (lf 598057)) (node (lf 3288670245) (lf 112161729380396) (lf 3288670245) (lf 3288670245)) (node (lf 4094107697) (lf 98962086740020) (lf 4094107697) (lf 4094107697)) (node (lf 15637979301) (lf 6789194534027151147028) (lf 15637979301) (lf 15637979301))) (node (node (lf 1140973581) (lf 3514795) (lf 1140973581) (lf 1140973581)) (node (lf 25841409253391) (lf 123158993305676) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564270277) (lf 1144040757645852726) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 7010591495007622332442) (lf 7315497005) (lf 7315497005))) (node (node (lf 1677910037) (lf 1105974) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025198314593337364) (lf 954849988058726430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 9298194958719975735382) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 7969822198936891752496) (lf 2023543) (lf 2023543))) (node (node (lf 105014031999119) (lf 139646903238710) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911276715) (lf 963864884297777196) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008925627905638600) (lf 7969786150348663422988) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3178761)))) (node (node (node (node (lf 548883) (lf 3277077) (lf 548883) (lf 548883)) (node (lf 1008894837821472912) (lf 116556286296071) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 103916399665325) (lf 9297969756748374245422) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389402701) (lf 1153003977508569102) (lf 8389402701) (lf 8389402701))) (node (node (lf 1812062219) (lf 3473729) (lf 1812062219) (lf 1812062219)) (node (lf 3959808043) (lf 126455514972206) (lf 3959808043) (lf 3959808043)) (node (lf 97926090784102505085681668) (lf 963869284357554228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365787996326) (lf 6493974572352735019030) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 5570224147) (lf 3457393) (lf 5570224147) (lf 5570224147)) (node (lf 7010555477762724118670) (lf 14228062292) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980293) (lf 1144016568390189114) (lf 13758980293) (lf 13758980293)) (node (lf 16040911023) (lf 1153018272367902752) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 1106040) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424645268) (lf 1008893184392773662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 1144052852273938544) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872496542763149099064) (lf 7010609525898806263864) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 106501) (lf 3277089) (lf 106501) (lf 106501)) (node (lf 99517145063587) (lf 138546787516421) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228309023) (lf 9297996778346138517550) (lf 4228309023) (lf 4228309023)) (node (lf 52232909873183) (lf 1153012773601722382) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 9887797121270329483268) (lf 3457357) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941055082509) (lf 138550545711156) (lf 26941055082509) (lf 26941055082509)) (node (lf 98530627489893313900199942) (lf 102260621656118) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007725) (lf 7010591492808599076886) (lf 1007725) (lf 1007725))) (node (node (lf 10182981044251920580612) (lf 3219847) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 91882494582086001678942224) (lf 126458870415456) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16040714383) (lf 9298194954321929224270) (lf 16040714383) (lf 16040714383)) (node (lf 974899) (lf 1044923081460269088) (lf 974899) (lf 974899))) (node (node (lf 18144022454287) (lf 95666437537838) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120639543) (lf 783720901215895596) (lf 8120639543) (lf 8120639543)) (node (lf 119311441649815) (lf 855780694478536752) (lf 119311441649815) (lf 119311441649815)) (node (lf 1139548161054703804) (lf 1153025970828460092) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 204807) (lf 3457325) (lf 204807) (lf 204807)) (node (lf 88859811120685952419553286) (lf 117658348077086) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 140200551768223) (lf 95665565417518) (lf 140200551768223) (lf 140200551768223)) (node (lf 17248821465) (lf 1153040261392826382) (lf 17248821465) (lf 17248821465))) (node (node (lf 96216999387275) (lf 3359067) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739076749) (lf 116560715481146) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646665) (lf 1035945568885194806) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 6789122479731647971354) (lf 1958091) (lf 1958091))) (node (node (lf 84023517546404981246148614) (lf 10603446277) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170915) (lf 7895981169550786134046) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 116556286525524) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 7010591501604692099110) (lf 8389599349) (lf 8389599349))) (node (node (lf 52228882882575) (lf 98964099989511) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064422427) (lf 1135001672419295276) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426865689) (lf 1044938474623098940) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249059068) (lf 140750776680518) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1384583) (lf 3424567) (lf 1384583) (lf 1384583)) (node (lf 7046832169) (lf 11543461932) (lf 7046832169) (lf 7046832169)) (node (lf 1441185969646010416) (lf 837768492777685044) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 134156258181284) (lf 1153018271562596372) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 3288473613) (lf 3457383) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943850287122169870) (lf 138552156323916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638143177) (lf 139646433427510) (lf 15638143177) (lf 15638143177)) (node (lf 16980484301) (lf 1153024869035114522) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797333) (lf 14227767301) (lf 2214797333) (lf 2214797333)) (node (lf 101716973740197) (lf 1134993975837900830) (lf 101716973740197) (lf 101716973740197)) (node (lf 46734814781461) (lf 1135024762164019286) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 7231970450385677025328) (lf 8121147447) (lf 8121147447))) (node (node (lf 855771900802187406) (lf 1135009369605242938) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 9224227824150620029082) (lf 9298122878036193493036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008925627905540248) (lf 1153024868095590412) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3293449)))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 117656670568534) (lf 11208532131) (lf 11208532131)) (node (lf 103916332548268) (lf 954858784151748654) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825498701915) (lf 7231817309306648477710) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 13624254603) (lf 3178821) (lf 13624254603) (lf 13624254603)) (node (lf 11745468587) (lf 139649654702126) (lf 11745468587) (lf 11745468587)) (node (lf 117111747289283) (lf 1135006070466101300) (lf 117111747289283) (lf 117111747289283)) (node (lf 1908841) (lf 7231844335302459260950) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 3391859) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715618958) (lf 123159664394326) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758931085) (lf 954876376740692046) (lf 13758931085) (lf 13758931085)) (node (lf 1144045712428351662) (lf 828750298675085344) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10404368998033136959498) (lf 16912539772) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 34638307680295) (lf 9298194927933650157598) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106587159) (lf 140754333843470) (lf 48934106587159) (lf 48934106587159)) (node (lf 1007675) (lf 7969849224932702535736) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1155205) (lf 3227941) (lf 1155205) (lf 1155205)) (node (lf 99517413531813) (lf 138547391594616) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 927837188803641390) (lf 8523341855) (lf 8523341855)) (node (lf 69825364418591) (lf 792711606051405838) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 918813498284261508) (lf 3457359) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 90673421238059478307651596) (lf 13825065014) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821735768159698950) (lf 1144016568389681206) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909387) (lf 1153022669743390742) (lf 909387) (lf 909387))) (node (node (lf 117110136283283) (lf 3441021) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318457409704) (lf 139653010145376) (lf 97318457409704) (lf 97318457409704)) (node (lf 15101190349) (lf 1135020364117508174) (lf 15101190349) (lf 15101190349)) (node (lf 2023669) (lf 6936768495413189017636) (lf 2023669) (lf 2023669))) (node (node (lf 34636831121431) (lf 1035923580733145134) (lf 34636831121431) (lf 34636831121431)) (node (lf 66524279119913) (lf 810742496966901804) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108004270019068102) (lf 140754334122032) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14093884496544902398014) (lf 1153040264479834172) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 204805) (lf 3440943) (lf 204805) (lf 204805)) (node (lf 1035920284480454790) (lf 10604118046) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1144019321196232862) (lf 1135002771931398190) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140752589619360) (lf 5682272796012252938260) (lf 140752589619360) (lf 140752589619360))) (node (node (lf 113811198697611) (lf 3490139) (lf 113811198697611) (lf 113811198697611)) (node (lf 8707655931444491223180) (lf 126456320278586) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973286981) (lf 1144031961552699446) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 720660609083113498) (lf 1663147) (lf 1663147))) (node (node (lf 118208171548823) (lf 11543085061) (lf 118208171548823) (lf 118208171548823)) (node (lf 837768498751226002) (lf 9297942726354516951070) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107586627) (lf 1035945568885227606) (lf 6107586627) (lf 6107586627)) (node (lf 8389566517) (lf 855775194974240806) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357615247) (lf 116557158711350) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124558541550600218) (lf 9297996777246626889772) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048137830297449857048) (lf 140751984681048) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 17249042656))) (node (node (node (lf 1384581) (lf 3359035) (lf 1384581) (lf 1384581)) (node (lf 12416524455) (lf 11543707692) (lf 12416524455) (lf 12416524455)) (node (lf 4765294659) (lf 918833286070501428) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1153024868632461332) (lf 1892455) (lf 1892455))) (node (node (lf 11879456911) (lf 3228009) (lf 11879456911) (lf 11879456911)) (node (lf 97318524510351) (lf 13825163342) (lf 97318524510351) (lf 97318524510351)) (node (lf 5302214723) (lf 954865383100809274) (lf 5302214723) (lf 5302214723)) (node (lf 7584211047) (lf 891797394923503642) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972959257) (lf 14362402902) (lf 5972959257) (lf 5972959257)) (node (lf 99517816152213) (lf 9297996769550045495326) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704818709) (lf 126451354222682) (lf 5704818709) (lf 5704818709)) (node (lf 7986798679) (lf 8560136023695180660784) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214846489) (lf 112159112429644) (lf 2214846489) (lf 2214846489)) (node (lf 1548349) (lf 1135001672419590188) (lf 1548349) (lf 1548349)) (node (lf 6376087579) (lf 6789068429939049660430) (lf 6376087579) (lf 6376087579)) (lf 3244301))))) (node (node (node (node (node (lf 286725) (lf 3244303) (lf 286725) (lf 286725)) (node (lf 6509830161) (lf 113257751363591) (lf 6509830161) (lf 6509830161)) (node (lf 68723570860085) (lf 1035922480349102124) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510305357) (lf 6493929531958414721038) (lf 6510305357) (lf 6510305357))) (node (node (lf 1384601) (lf 3522875) (lf 1384601) (lf 1384601)) (node (lf 12416589993) (lf 102266258800686) (lf 12416589993) (lf 12416589993)) (node (lf 14161584323) (lf 8486457135990288580660) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 6789095455934860443670) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879587985) (lf 3391851) (lf 11879587985) (lf 11879587985)) (node (lf 131404458762415) (lf 138552290541646) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758980235) (lf 102262098313274) (lf 13758980235) (lf 13758980235)) (node (lf 7449927759) (lf 6936723457217891975200) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877015) (lf 15435874309) (lf 14563877015) (lf 14563877015)) (node (lf 134702591025301) (lf 9298113863140357341214) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 138546787582042) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 1153029268558086192) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335435) (lf 3162395) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 9060614234) (lf 12013887651) (lf 12013887651)) (node (lf 138551150149804) (lf 95665028251694) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825498701903) (lf 6936696425724523053070) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 13624369291) (lf 3162439) (lf 13624369291) (lf 13624369291)) (node (lf 12550791339) (lf 116560312827956) (lf 12550791339) (lf 12550791339)) (node (lf 14295834821) (lf 9298194940028278063156) (lf 14295834821) (lf 14295834821)) (node (lf 13282160193960348811304) (lf 1153012774138593302) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12013756563) (lf 3408249) (lf 12013756563) (lf 12013756563)) (node (lf 3288719401) (lf 139652339056726) (lf 3288719401) (lf 3288719401)) (node (lf 12322920488879339946054) (lf 9371909873022863589454) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1657386792527921200) (lf 7969849211738563002400) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 837756402512576650) (lf 810742499852582956) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 93696104730988573316399126) (lf 783720896786710572) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151174) (lf 846764697520144416) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675347516) (lf 891813887597920312) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 188423) (lf 3211559) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 95668115193886) (lf 1368103) (lf 1368103)) (node (lf 69823216705583) (lf 8265105211006091182126) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658228184424395685918) (lf 1153022669206519822) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 43432789811215) (lf 3490135) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460059277) (lf 15435874358) (lf 103915460059277) (lf 103915460059277)) (node (lf 127008023044291) (lf 1144027563506122806) (lf 127008023044291) (lf 127008023044291)) (node (lf 614443) (lf 1153025968278323222) (lf 614443) (lf 614443))) (node (node (lf 954862087049461892) (lf 3408255) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3691421747) (lf 983152) (lf 3691421747) (lf 3691421747)) (node (lf 15101173905) (lf 1008922871206723668) (lf 15101173905) (lf 15101173905)) (node (lf 2023635) (lf 1153040262869221412) (lf 2023635) (lf 2023635))) (node (node (lf 17044242358287) (lf 1144009971790233646) (lf 17044242358287) (lf 17044242358287)) (node (lf 12416614568) (lf 927836086473244716) (lf 12416614568) (lf 12416614568)) (node (lf 1108003719927611542) (lf 140749837197368) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310388927) (lf 972881979425620030) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 598033) (lf 3375413) (lf 598033) (lf 598033)) (node (lf 3288670247) (lf 98967589650476) (lf 3288670247) (lf 3288670247)) (node (lf 4228325425) (lf 927840484519755828) (lf 4228325425) (lf 4228325425)) (node (lf 15906709669) (lf 6493974571253223391252) (lf 15906709669) (lf 15906709669))) (node (node (lf 7600842271574581174406) (lf 3318163) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34637904994343) (lf 116561923440716) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564270279) (lf 138546787336246) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 792718203121172506) (lf 7584194605) (lf 7584194605))) (node (node (lf 963857191877664902) (lf 12080701492) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33538661720085) (lf 9297969747952281223198) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 9298167937122211463254) (lf 14430134467) (lf 14430134467)) (node (lf 2007253) (lf 1153049059096592422) (lf 2007253) (lf 2007253))) (node (node (lf 87421577519247) (lf 138546787041285) (lf 87421577519247) (lf 87421577519247)) (node (lf 105016045559963) (lf 8486457131592242069548) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709622509721) (lf 1153011673955860492) (lf 123709622509721) (lf 123709622509721)) (lf 3514795)))) (node (node (node (node (lf 286731) (lf 3178773) (lf 286731) (lf 286731)) (node (lf 1008894837821472912) (lf 116555749425157) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8389107757) (lf 9372080991117006307372) (lf 8389107757) (lf 8389107757)) (node (lf 8389353549) (lf 7231799294908138962958) (lf 8389353549) (lf 8389353549))) (node (node (lf 1138699) (lf 3375425) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 117659421818926) (lf 1400875) (lf 1400875)) (node (lf 945866985711370435) (lf 963869282344288308) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 128108608413863) (lf 7969687076654419230742) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1543675923) (lf 3375473) (lf 1543675923) (lf 1543675923)) (node (lf 105015105872015) (lf 123159530176596) (lf 105015105872015) (lf 105015105872015)) (node (lf 5167947789) (lf 9298194943326812946490) (lf 5167947789) (lf 5167947789)) (node (lf 7449731119) (lf 7010555469509138186272) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416458905) (lf 917511) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424759956) (lf 963857189192777758) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 972894631594852500) (lf 1135033558256975974) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13872496543863466033208) (lf 1153040263674527792) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (node (lf 10773096719422698307588) (lf 1135030260326170720) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4228341791) (lf 7822257252446690033710) (lf 4228341791) (lf 4228341791)) (node (lf 69825364451415) (lf 8560009904213916385294) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 9887797105876965343236) (lf 3293511) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 6862972516324592599178) (lf 126455917625396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 47834058006599) (lf 1144013269855305780) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108541313192) (lf 792716004097916950) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 46732801122323) (lf 3506553) (lf 46732801122323) (lf 46732801122323)) (node (lf 7583703085) (lf 983130) (lf 7583703085) (lf 7583703085)) (node (lf 13893197967) (lf 1144027563506221134) (lf 13893197967) (lf 13893197967)) (node (lf 958515) (lf 1153030366995988512) (lf 958515) (lf 958515))) (node (node (lf 102264984453258) (lf 94566926385196) (lf 102264984453258) (lf 102264984453258)) (node (lf 66524279136309) (lf 783720899202629676) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748167) (lf 846773493613166640) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513900345131196) (lf 1153040264211398712) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1237127) (lf 3326247) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 112160789856286) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911243935) (lf 9298122879135705120814) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332690018337) (lf 1153025967741452302) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81605370723237347941498886) (lf 3277145) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304812916909) (lf 17046683702) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466154191170060422) (lf 1135023662652096566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 140747555454998) (lf 1941707) (lf 1941707))) (node (node (lf 47832447049751) (lf 3539327) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959840803) (lf 17046683768) (lf 3959840803) (lf 3959840803)) (node (lf 123159128408208) (lf 1008922872280514644) (lf 123159128408208) (lf 123159128408208)) (node (lf 1728691) (lf 7010555472807673069606) (lf 1728691) (lf 1728691))) (node (node (lf 52228882915343) (lf 98963563118597) (lf 52228882915343) (lf 52228882915343)) (node (lf 101716906541208) (lf 1035922479140749356) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526963769431) (lf 891816086956720188) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153061709118554302) (lf 1153040265016705092) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 79791760605869320014184452) (lf 3522869) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3825541157) (lf 113261241024556) (lf 3825541157) (lf 3825541157)) (node (lf 4094107681) (lf 1135006070465806388) (lf 4094107681) (lf 4094107681)) (node (lf 15906414757) (lf 6936768486617095995412) (lf 15906414757) (lf 15906414757))) (node (node (lf 2214731791) (lf 3359079) (lf 2214731791) (lf 2214731791)) (node (lf 34637770711055) (lf 126457528238156) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638012101) (lf 138546787516470) (lf 15638012101) (lf 15638012101)) (node (lf 2072813) (lf 7969822186842263846938) (lf 2072813) (lf 2072813))) (node (node (lf 2214797335) (lf 12483338298) (lf 2214797335) (lf 2214797335)) (node (lf 93091568007182266614972436) (lf 963857187447685150) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5973385299) (lf 9371981935014948159574) (lf 5973385299) (lf 5973385299)) (node (lf 8523817079) (lf 828759094768107568) (lf 8523817079) (lf 8523817079))) (node (node (lf 7010483411371519295630) (lf 954865384510095418) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 105015911276699) (lf 8265105209906579554348) (lf 105015911276699) (lf 105015911276699)) (node (lf 8265118743802991411352) (lf 1153018271025725452) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3211529)))) (node (node (node (node (lf 548899) (lf 3293461) (lf 548899) (lf 548899)) (node (lf 123156108083344) (lf 1135023663256404052) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021045) (lf 837765192095285294) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389304397) (lf 5903651735997144842254) (lf 8389304397) (lf 8389304397))) (node (node (lf 9597722763) (lf 3522881) (lf 9597722763) (lf 9597722763)) (node (lf 3154468875) (lf 11677859886) (lf 3154468875) (lf 3154468875)) (node (lf 11953832472922519257092) (lf 1035926877187555380) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1071984270166769830) (lf 6789122477532624715798) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 3422773267) (lf 3482023) (lf 3422773267) (lf 3422773267)) (node (lf 8781505959783715651750) (lf 138552693194836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980237) (lf 954875278705459276) (lf 13758980237) (lf 13758980237)) (node (lf 17114718415) (lf 6936804522011184791584) (lf 17114718415) (lf 17114718415))) (node (node (lf 50031738740763) (lf 16912449541) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638441930791) (lf 86868935524382) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098997070629994644) (lf 138001326563388) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1024123) (lf 7969840217733447778360) (lf 1024123) (lf 1024123)))) (node (node (node (lf 172037) (lf 3293473) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 138547391594608) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341879) (lf 9371783754641110941742) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451359) (lf 6789194530728616263694) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 112711552835723) (lf 3359055) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538393350157) (lf 139650057355316) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217785703672605851654) (lf 102262098051126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893003) (lf 7305739397988488773654) (lf 893003) (lf 893003))) (node (node (lf 83418980840614172431630340) (lf 3375485) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524526761) (lf 15033303136) (lf 97318524526761) (lf 97318524526761)) (node (lf 131405532684431) (lf 9371981930616901648462) (lf 131405532684431) (lf 131405532684431)) (node (lf 811059) (lf 140748226543648) (lf 811059) (lf 811059))) (node (node (lf 34636831121435) (lf 918829990421299246) (lf 34636831121435) (lf 34636831121435)) (node (lf 66524279136281) (lf 9297942734051098345516) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804250415255) (lf 96763667791920) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089087) (lf 1153029269363392572) (lf 2089087) (lf 2089087)))) (node (node (node (lf 335879) (lf 3522861) (lf 335879) (lf 335879)) (node (lf 127005338427555) (lf 10603937822) (lf 127005338427555) (lf 127005338427555)) (node (lf 105015844126878) (lf 1135002771931217966) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101272225) (lf 1044913185855619086) (lf 15101272225) (lf 15101272225))) (node (node (lf 96217938927759) (lf 3391835) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304812884109) (lf 117660227125306) (lf 130304812884109) (lf 130304812884109)) (node (lf 4899528773) (lf 117655261069366) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 7010483408616565243930) (lf 1958059) (lf 1958059))) (node (node (lf 84023517546408279848181766) (lf 10604290078) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170899) (lf 774706005379743774) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1135023662652325972) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 1153022670817132582) (lf 8121131093) (lf 8121131093))) (node (node (lf 52231030431767) (lf 1135006070465789957) (lf 52231030431767) (lf 52231030431767)) (node (lf 32439015923739) (lf 8264979109117012951084) (lf 32439015923739) (lf 32439015923739)) (node (lf 103971162662587912732344344) (lf 140750105632828) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304291885280) (lf 140751984640088) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1646727) (lf 3473719) (lf 1646727) (lf 1646727)) (node (lf 7046897705) (lf 123156845821996) (lf 7046897705) (lf 7046897705)) (node (lf 1441185969646010400) (lf 8264979113515059462196) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 129757942939812) (lf 7010591491709087449108) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 3288604689) (lf 3539303) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943850287122137102) (lf 139651667968076) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663051) (lf 918836586081779770) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 7969849208440028119066) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410069) (lf 14228168788) (lf 3825410069) (lf 3825410069)) (node (lf 101716973740181) (lf 1144001175226859550) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385285) (lf 123152819290202) (lf 5973385285) (lf 5973385285)) (node (lf 8523800679) (lf 7305757426680649449520) (lf 8523800679) (lf 8523800679))) (node (node (lf 855771900802154638) (lf 1144016568860000314) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 9224227824150619963546) (lf 1008900880974168108) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008925627771322520) (lf 140746884366348) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3326217)))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 117655797940229) (lf 11476967587) (lf 11476967587)) (node (lf 1135011022429913260) (lf 963865983540707374) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690034719) (lf 693632414249074702) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 10403045515) (lf 3195205) (lf 10403045515) (lf 10403045515)) (node (lf 11611234467) (lf 12080037940) (lf 11611234467) (lf 11611234467)) (node (lf 13758931139) (lf 1144013269855060020) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642343) (lf 7969714098252183502870) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161191059) (lf 3424627) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 126458199326806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906480269) (lf 954876378217087054) (lf 15906480269) (lf 15906480269)) (node (lf 1657386792662171752) (lf 1153022670414479392) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10404369013426501148690) (lf 17046757502) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 34638307581975) (lf 1134993975838375966) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 846758100450377748) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072827) (lf 855785090578890808) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1220741) (lf 3260709) (lf 1220741) (lf 1220741)) (node (lf 11611218085) (lf 139646903238776) (lf 11611218085) (lf 11611218085)) (node (lf 34638576148527) (lf 8265096203806836424750) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364353055) (lf 1153018271159943182) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 7527046280383705464964) (lf 3490127) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511147) (lf 14227767350) (lf 103915728511147) (lf 103915728511147)) (node (lf 127007486189767) (lf 954876376337989686) (lf 127007486189767) (lf 127007486189767)) (node (lf 909355) (lf 846759199626461206) (lf 909355) (lf 909355))) (node (node (lf 117110136316053) (lf 3473789) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318457409680) (lf 15435956326) (lf 97318457409680) (lf 97318457409680)) (node (lf 13893214353) (lf 8486466160781729382484) (lf 13893214353) (lf 13893214353)) (node (lf 2056437) (lf 1153018272636338212) (lf 2056437) (lf 2056437))) (node (node (lf 52229017165847) (lf 95666438012974) (lf 52229017165847) (lf 52229017165847)) (node (lf 8120639529) (lf 810742498443296812) (lf 8120639529) (lf 8120639529)) (node (lf 972895731106496662) (lf 846777891659677752) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14093884496544365527102) (lf 140750105591868) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 335877) (lf 3457327) (lf 335877) (lf 335877)) (node (lf 1035923583082487942) (lf 10604183582) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 139650795946142) (lf 1144009971320356910) (lf 139650795946142) (lf 139650795946142)) (node (lf 843875) (lf 5903633724897170210836) (lf 843875) (lf 843875))) (node (node (lf 113811198828687) (lf 3539291) (lf 113811198828687) (lf 113811198828687)) (node (lf 8707709976289488486540) (lf 12483166266) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047028805) (lf 123151745499190) (lf 7047028805) (lf 7047028805)) (node (lf 1126030764565676202) (lf 1153009475872096282) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 118208171532435) (lf 11543830572) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482805) (lf 9371729702649489375262) (lf 1482805) (lf 1482805)) (node (lf 6107586579) (lf 117655261102166) (lf 6107586579) (lf 6107586579)) (node (lf 7852433461) (lf 1153025969352065062) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014166282395) (lf 8926216246) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178115550791936065562) (lf 918828889500385324) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622509781) (lf 17180680286) (lf 123709622509781) (lf 123709622509781)) (lf 3162371))) (node (node (node (lf 1646725) (lf 3391803) (lf 1646725) (lf 1646725)) (node (lf 15637749927) (lf 138550008840236) (lf 15637749927) (lf 15637749927)) (node (lf 5033746499) (lf 918833287546896436) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 1153029266679037972) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187983) (lf 3260777) (lf 1187983) (lf 1187983)) (node (lf 105015240155303) (lf 123159127523406) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107553867) (lf 954865383637680186) (lf 6107553867) (lf 6107553867)) (node (lf 8523751535) (lf 972862188216320026) (lf 8523751535) (lf 8523751535))) (node (node (lf 5973155865) (lf 1089626) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447589) (lf 7896134291938117009438) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530437) (lf 126451891093594) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 1153024870511509552) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846481) (lf 112159112495180) (lf 2214846481) (lf 2214846481)) (node (lf 4094124085) (lf 1144008871808548908) (lf 4094124085) (lf 4094124085)) (node (lf 6107586587) (lf 1153002877996924942) (lf 6107586587) (lf 6107586587)) (lf 3260685))))) (node (node (node (node (node (lf 155655) (lf 3260687) (lf 155655) (lf 155655)) (node (lf 10625756950164884619280) (lf 963886877416013908) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 68723570860077) (lf 9298194935630231552044) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402715) (lf 6789077437138304417806) (lf 8389402715) (lf 8389402715))) (node (node (lf 1646745) (lf 3244349) (lf 1646745) (lf 1646745)) (node (lf 15637815465) (lf 112161863598126) (lf 15637815465) (lf 15637815465)) (node (lf 13624729795) (lf 954862084565925940) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 7010456384819777716246) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1319057) (lf 3457387) (lf 1319057) (lf 1319057)) (node (lf 131403519221903) (lf 139651802185806) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893198019) (lf 1135009369000984634) (lf 13893198019) (lf 13893198019)) (node (lf 7449927727) (lf 1153012774809681952) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805780629) (lf 15436144742) (lf 10805780629) (lf 10805780629)) (node (lf 103915996881045) (lf 963857187716382750) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 1144052852273938522) (lf 134704738771093) (lf 134704738771093)) (node (lf 66527500640313) (lf 7969885249331675054128) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597579) (lf 3195163) (lf 1597579) (lf 1597579)) (node (lf 801734203301724323) (lf 8926462042) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1564735) (lf 95665565122606) (lf 1564735) (lf 1564735)) (node (lf 53332689936415) (lf 7010483402019495477262) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 117659824472116) (lf 11745452171) (lf 11745452171)) (node (lf 14295867589) (lf 1135006070466281524) (lf 14295867589) (lf 14295867589)) (node (lf 13282196222757367775272) (lf 6789194535126662774806) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 14161240211) (lf 3424633) (lf 14161240211) (lf 14161240211)) (node (lf 3288719377) (lf 15033172058) (lf 3288719377) (lf 3288719377)) (node (lf 12322920480632667160590) (lf 113257214591054) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974965) (lf 855771896439357472) (lf 974965) (lf 974965))) (node (node (lf 86871821664394) (lf 918828890909671468) (lf 86871821664394) (lf 86871821664394)) (node (lf 1515577) (lf 7527055302971760164908) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 846766896543399972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719037) (lf 1153030368606601272) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 319495) (lf 3227943) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 98966650126366) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823216705567) (lf 8486466139891008454702) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 846754801579950094) (lf 1843297) (lf 1843297))) (node (node (lf 43433863667727) (lf 3178841) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915728511141) (lf 917558) (lf 103915728511141) (lf 103915728511141)) (node (lf 127008023109831) (lf 1035944469373550646) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 972859989193064470) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 954862087250813060) (lf 3441023) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3959857203) (lf 16912449648) (lf 3959857203) (lf 3959857203)) (node (lf 123159128408264) (lf 1035944469373599828) (lf 123159128408264) (lf 123159128408264)) (node (lf 2023603) (lf 140748494979108) (lf 2023603) (lf 2023603))) (node (node (lf 34636696870935) (lf 98964972421172) (lf 34636696870935) (lf 34636696870935)) (node (lf 12416614552) (lf 954857684640120876) (lf 12416614552) (lf 12416614552)) (node (lf 1777753) (lf 140749837393976) (lf 1777753) (lf 1777753)) (node (lf 1153061709118619886) (lf 1153040264614051902) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 335897) (lf 3391797) (lf 335897) (lf 335897)) (node (lf 3825541159) (lf 11543167020) (lf 3825541159) (lf 3825541159)) (node (lf 4228325409) (lf 954862082686631988) (lf 4228325409) (lf 4228325409)) (node (lf 16443580613) (lf 6789122476433113088020) (lf 16443580613) (lf 16443580613))) (node (node (lf 7600842271574514024582) (lf 3342687) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941189316623) (lf 117661435084876) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012103) (lf 126451891093558) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 1153018271965249562) (lf 8389501005) (lf 8389501005))) (node (node (lf 963857191810515078) (lf 1089590) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 64324987297813) (lf 918821190502891550) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 1035945569556414550) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 6936804530807277813808) (lf 2007221) (lf 2007221))) (node (node (lf 105014032031895) (lf 138547391594550) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916399648923) (lf 954857686519414828) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622493385) (lf 1153012773467504652) (lf 123709622493385) (lf 123709622493385)) (lf 3547567)))) (node (node (node (node (lf 548875) (lf 3195157) (lf 548875) (lf 548875)) (node (lf 123156108132504) (lf 116557158940756) (lf 123156108132504) (lf 123156108132504)) (node (lf 68723570810925) (lf 7822230230848925761582) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510256205) (lf 675618015739559950) (lf 6510256205) (lf 6510256205))) (node (node (lf 1006739467) (lf 3408193) (lf 1006739467) (lf 1006739467)) (node (lf 3154485291) (lf 11677679662) (lf 3154485291) (lf 3154485291)) (node (lf 1613893) (lf 8486466143189543338036) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 693636812295585814) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812111379) (lf 3408241) (lf 1812111379) (lf 1812111379)) (node (lf 131403384938639) (lf 126458065109076) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315496973) (lf 1135009369001164858) (lf 7315496973) (lf 7315496973)) (node (lf 17114718439) (lf 7969786161343779700768) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563942553) (lf 1106032) (lf 14563942553) (lf 14563942553)) (node (lf 9002839869819446395028) (lf 963857189729648670) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098997070630109332) (lf 1135033558257041510) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 113643491687329514818043960) (lf 140749300285488) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 7158066364012550996100) (lf 3211553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773132748219717271556) (lf 126452763590758) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8523341883) (lf 837765195719196718) (lf 8523341883) (lf 8523341883)) (node (lf 52232909938719) (lf 1153009475066789902) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 81000834017446539126980612) (lf 3342663) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 12080513076) (lf 1417261) (lf 1417261)) (node (lf 56630151028807) (lf 9372080995515052818484) (lf 56630151028807) (lf 56630151028807)) (node (lf 909421) (lf 1153018271696814102) (lf 909421) (lf 909421))) (node (node (lf 46732801155093) (lf 3539321) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703081) (lf 16912449626) (lf 7583703081) (lf 7583703081)) (node (lf 16040714439) (lf 1008919573745631310) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 972865486751203360) (lf 974947) (lf 974947))) (node (node (lf 1302559) (lf 1135001673023848492) (lf 1302559) (lf 1302559)) (node (lf 3825655849) (lf 8264925065921484406828) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748119) (lf 1130506872374657072) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606975676) (lf 140749837156408) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1368199) (lf 3375405) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 113260301500446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551866543) (lf 1035923578652672046) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510288929) (lf 1153029266276384782) (lf 6510288929) (lf 6510288929))) (node (node (lf 81605370723245044590043142) (lf 3293529) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 130304007577741) (lf 112162668904506) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466157489772093574) (lf 117653784674358) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941675) (lf 1153049058022850582) (lf 1941675) (lf 1941675))) (node (node (lf 84022336846697872777953286) (lf 116557158711303) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840787) (lf 139654889193596) (lf 3959840787) (lf 3959840787)) (node (lf 123159128375440) (lf 1035944470044786772) (lf 123159128375440) (lf 123159128375440)) (node (lf 1126035163149123762) (lf 792724800190939174) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 52231030431771) (lf 98964972896308) (lf 52231030431771) (lf 52231030431771)) (node (lf 1531963) (lf 94565516623916) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 972880880249536572) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148555360443678910) (lf 140750642462788) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1187975) (lf 3359031) (lf 1187975) (lf 1187975)) (node (lf 7046766629) (lf 116559775957036) (lf 7046766629) (lf 7046766629)) (node (lf 4094042145) (lf 1144013269854765108) (lf 4094042145) (lf 4094042145)) (node (lf 16443285669) (lf 7010555462912068419604) (lf 16443285669) (lf 16443285669))) (node (node (lf 3288473615) (lf 3408231) (lf 3288473615) (lf 3288473615)) (node (lf 91276186993368266130636814) (lf 13691125836) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1777865) (lf 139646433361974) (lf 1777865) (lf 1777865)) (node (lf 1941709) (lf 828747000140202010) (lf 1941709) (lf 1941709))) (node (node (lf 3825410071) (lf 12483354682) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025196665124454420) (lf 86867458834462) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972369429) (lf 117655798153302) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 1153022671488221232) (lf 8121147495) (lf 8121147495))) (node (node (lf 720663361889681550) (lf 102263507599418) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 105015911211163) (lf 963864885774172204) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008925627905638552) (lf 828739303558807564) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3227913)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1135023662652096519) (lf 1335331) (lf 1335331)) (node (lf 139100906021037) (lf 918829986595913774) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690034775) (lf 6493947546356924235790) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 10403029131) (lf 3547567) (lf 10403029131) (lf 10403029131)) (node (lf 3959775267) (lf 11677925422) (lf 3959775267) (lf 3959775267)) (node (lf 11953868501719538221060) (lf 98963563429940) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108013067185733798) (lf 6936696430122569564182) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 10134659219) (lf 3539313) (lf 10134659219) (lf 10134659219)) (node (lf 8781442908838841073806) (lf 139652204838996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 112713566560397) (lf 1035940071327088716) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 7010591498306157215776) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738707987) (lf 16912523388) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638441930775) (lf 1134993975838195742) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 846753702403866636) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 846777891324133432) (lf 1040507) (lf 1040507)))) (node (node (node (lf 303109) (lf 3178789) (lf 303109) (lf 303109)) (node (lf 11611185315) (lf 138546787516423) (lf 11611185315) (lf 11611185315)) (node (lf 4228243487) (lf 918829989012013102) (lf 4228243487) (lf 4228243487)) (node (lf 69825364418639) (lf 6936768483318561112078) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 112711552868493) (lf 3408207) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538124849165) (lf 12482723894) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821732469624815622) (lf 102262634922038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 7969822184643240591382) (lf 892971) (lf 892971))) (node (node (lf 10182981059645284720644) (lf 3391869) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 97318524526737) (lf 15033368672) (lf 97318524526737) (lf 97318524526737)) (node (lf 1071970524325265550) (lf 1135020364117442638) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 679987) (lf 1153049058693939232) (lf 679987) (lf 679987))) (node (node (lf 52229017165851) (lf 927837189676056622) (lf 52229017165851) (lf 52229017165851)) (node (lf 3825639465) (lf 810742494550982700) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 140749300326448) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544902529118) (lf 1153030368875036732) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 598023) (lf 3359023) (lf 598023) (lf 598023)) (node (lf 783718705347707014) (lf 123155906297886) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 139650796044462) (lf 1008901981559586862) (lf 139650796044462) (lf 139650796044462)) (node (lf 141302345441441) (lf 140747018584078) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 96217938911371) (lf 3440987) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936768500368374268044) (lf 12482986042) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973286983) (lf 117655797940278) (lf 5973286983) (lf 5973286983)) (node (lf 2056395) (lf 7231844337501482516506) (lf 2056395) (lf 2056395))) (node (node (lf 87421443301523) (lf 10603446279) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550824099) (lf 9297933719155262193694) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 1135023662652391508) (lf 6107603027) (lf 6107603027)) (node (lf 8121131061) (lf 846767995719483430) (lf 8121131061) (lf 8121131061))) (node (node (lf 52231030431759) (lf 1135006071070359604) (lf 52231030431759) (lf 52231030431759)) (node (lf 94905178124558541550665770) (lf 837764096207568940) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048106303450790821912) (lf 140754334220348) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 141304291885280) (lf 1153049062452035672) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1187973) (lf 3522871) (lf 1187973) (lf 1187973)) (node (lf 11342766245) (lf 126455380754476) (lf 11342766245) (lf 11342766245)) (node (lf 1441185969645944864) (lf 837768494254080052) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 134155989450916) (lf 828743701605318676) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 9731956877) (lf 3178857) (lf 9731956877) (lf 9731956877)) (node (lf 97318524510375) (lf 116562057658446) (lf 97318524510375) (lf 97318524510375)) (node (lf 5302231115) (lf 9298086856935755857978) (lf 5302231115) (lf 5302231115)) (node (lf 15906480301) (lf 855768597904474138) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893717) (lf 14227767303) (lf 5972893717) (lf 5972893717)) (node (lf 103915996995749) (lf 7527109338470707314718) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973385237) (lf 1135030259721961562) (lf 5973385237) (lf 5973385237)) (node (lf 8523800663) (lf 7969840213335401267248) (lf 8523800663) (lf 8523800663))) (node (node (lf 855771350710796430) (lf 963882479369502796) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9224218816401005428890) (lf 1035922479141044268) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087635) (lf 5682263785514463297550) (lf 6376087635) (lf 6376087635)) (lf 3178765)))) (node (node (node (node (lf 1138823) (lf 3277079) (lf 1138823) (lf 1138823)) (node (lf 12013838499) (lf 7516930053) (lf 12013838499) (lf 12013838499)) (node (lf 138551150198964) (lf 95663551856686) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332690001999) (lf 1153006176531857422) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 11476787339) (lf 3260741) (lf 11476787339) (lf 11476787339)) (node (lf 12550774955) (lf 102266661453876) (lf 12550774955) (lf 12550774955)) (node (lf 14295802051) (lf 1008905280094470196) (lf 14295802051) (lf 14295802051)) (node (lf 62129454243913) (lf 720658410059857942) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403111059) (lf 3539315) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 14362214486) (lf 1450033) (lf 1450033)) (node (lf 1062962225558880396) (lf 963883575995449422) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510992432) (lf 7969840204539308245024) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10404369013426501148682) (lf 954849991347306526) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 93696104730989123407855654) (lf 1144001175227334686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775720983) (lf 846759199962005526) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089211) (lf 1153025970560024632) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1351813) (lf 3309861) (lf 1351813) (lf 1351813)) (node (lf 12148088997) (lf 139646433427463) (lf 12148088997) (lf 12148088997)) (node (lf 34638576148511) (lf 954858786031042606) (lf 34638576148511) (lf 34638576148511)) (node (lf 105784551419033653416149022) (lf 7010591488410552565774) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 918828891447050372) (lf 3359063) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390292621) (lf 14362001462) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023060679) (lf 113255738097718) (lf 127008023060679) (lf 127008023060679)) (node (lf 811083) (lf 1153024868766679062) (lf 811083) (lf 811083))) (node (node (lf 810731505810817156) (lf 3539325) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97318457376912) (lf 15436021862) (lf 97318457376912) (lf 97318457376912)) (node (lf 15101190345) (lf 963886876006727764) (lf 15101190345) (lf 15101190345)) (node (lf 2007251) (lf 7010591500505180471332) (lf 2007251) (lf 2007251))) (node (node (lf 34636831121423) (lf 95666438078510) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120639513) (lf 810742498980167724) (lf 8120639513) (lf 8120639513)) (node (lf 1108004270019068054) (lf 855785090914435128) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 115457101795695841518534718) (lf 1153049060572987452) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598021) (lf 3522863) (lf 598021) (lf 598021)) (node (lf 1035923583015338118) (lf 138549069316126) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4228358201) (lf 1135002771931463726) (lf 4228358201) (lf 4228358201)) (node (lf 811075) (lf 6789077440436839301140) (lf 811075) (lf 811075))) (node (node (lf 6420178585566483398790) (lf 3162463) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 12483231802) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047159881) (lf 126450683035702) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 1153012774407028762) (lf 1941613) (lf 1941613))) (node (node (lf 711652314142883974) (lf 11678031918) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 29140480991253) (lf 810734797969588254) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430150867) (lf 1135024762163773526) (lf 14430150867) (lf 14430150867)) (node (lf 2072821) (lf 972868785286086694) (lf 2072821) (lf 2072821))) (node (node (lf 88521357582479) (lf 8926396470) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124557991190806554) (lf 927836088755142700) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441764553) (lf 1152999579327774732) (lf 119311441764553) (lf 119311441764553)) (lf 3195139))) (node (node (node (lf 1253521) (lf 3440955) (lf 1253521) (lf 1253521)) (node (lf 11879653541) (lf 139649520484396) (lf 11879653541) (lf 11879653541)) (node (lf 97322144410151951708749891) (lf 927840486801653812) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108203214782563847118798918) (lf 972858889681436692) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715085) (lf 3309929) (lf 10805715085) (lf 10805715085)) (node (lf 97318524477583) (lf 126457662455886) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302214667) (lf 963872582355566650) (lf 5302214667) (lf 5302214667)) (node (lf 7584211023) (lf 140747823890458) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268893333) (lf 1106010) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447573) (lf 927828390697353246) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 1135033558256894042) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 7969849220534656024624) (lf 7986667575) (lf 7986667575))) (node (node (lf 53328528793617) (lf 1135019265209892940) (lf 53328528793617) (lf 53328528793617)) (node (lf 4094124077) (lf 1008900882047959084) (lf 4094124077) (lf 4094124077)) (node (lf 6107521051) (lf 5682272792713718054926) (lf 6107521051) (lf 6107521051)) (lf 3326221))))))
set_option maxRecDepth 524288 in
private def p39881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df4125868090f71e544a047e98fd221ea3d2c7950f4921ae1b482b910d6214e48a8852a2c33d0c73d83631f313f867f08474a2bf20940cc515d852643ea7fac2931fe941ae15e86dc92831e9483589409177245445d515b8c5a1eda8acc93f200211ca85fc795217e1e928abc64b14ad45561a38368a2a744148a7515185220ffc87d514f868a0ea41cf4895912a1ce444b891ea29b217444048579286215a8a5d00b111923c647889291171116e3cf87a10606116a8a4c7030cfd1fbe49087ef00d9451e0c1808aa28b0bf412c5143918e20664988818a2830634893491b9272246c39c512d840e44b440e513f9192203e499880ea27b04340a8513b8bf62e5a3fcc18502bd067e0cf87f8a273133429b5137868e0d246365135874244ce4a38873925221ca48ec929123a1ce2433c93910cd44c6416880192622002897c2071197232c896c9211061348e8968d231abd44b631686371a5544ae49987f8a253063c893c10501154496083808aa247011440d8150a24301b411688390fd91fc603687f11199447e025831c9077248441d511d81fa022a88dcfe108e506ae0c8808a835306ac01181a89a4718c4691511987b6443c300459584d608aa2c6c58d0e7e165288bc4890902162a88ac1070426444e043854ea2230d641ab90aaa1671e7c38b90b2a21f221444b88dc8f931e7c3c0870f0f9144363cd844111d141c63ce9070918324a44604fed8dfa18b43bb8feca21704240455109912e2212883c4ef0b79441643a88f3922a23ca83ac79b088241d2881c32105e544063cd8349087e0f5a4a0c94110f61ee63cb87b90e660f5a87fd00b126943f618f8314a1f71e6c2149074a1f304242a890f781120d0287ac42d1fc943ce372908a916b250c45a46838cba1a0a878c7750e061eda877c0fb01c143b6258867ea1d73f6c14283cca1d310341908476a1cf13b404550e5905a20964988824a1c71fc403650e185061ab243cc8e510f1437e2ac85a6a1a3177486850dd8f42113c3e647e98fd2213a86dc6fd0f6d241e48386c6a1b31e0c3e350d789623f4a49bc7950eee1eea3f1c7e3126d435615286dca1a71e84152844f0e2e1f3c3a383f8a1a3157c2df50cf8e821d342c750cd8f420a94227871707e21d1c3e748d39286234a3dec7970f79432e38487bca0071e8480150c9926e24e444748e98ef21eea3f2c7e511d1431e08f81a6a18b047c0b345ef8ec2163a2f5c5eb010e17ba2e1c5610ac600ba19ec7a108a21f3a19dc33d01020cea2dec5c30e8a16f2861c70b0f2e1de422487b8a1831424283802ea17f217c85ec7970eea1c0c3dc50bb8e2242e626390b78f0a1a6285ac501212542ce22787c8a16309f413b86729fdb3fb43db49038fd2240c36349058d8e0bc4482893910b1236e3f288daa15f24e446a50ad8de21ece3d084170ebe1eca855c5050a0600ba2a6c54d11a942a601581a6a14f1d3c245c0a50916049c01750a585fa0cfa851c32d0e3d42863b085dd0b1d427e83d8946a13b1ddc31b87b691672454459509b8de61ec284cc9371272243a84bcfdf1219425637290770e3e215c4a1890ca1271bdc8255091829a16aa847c6fd211b1e5c3dc508b865a1c82844c75f0dda19ca843c0dd054a113418c5085854a0c62841c6f120954206191872090bf41ac4a047e78fce217a83fc46b073d41f642d907b925223c283cc29305e141de147832305e10f1e1e386c68d0712c4341507586920f5a839c29306920f7a837c6c920dd1ede3cb87b6a0e31d843d5506f8ebe19ca836c29306520bc2835c9431269217648a885ca0d3095c389825aa0cf013c12b87132045419601d905d027d1fc648587f087271204265438987121d041c95063820a0852830c04f04f20bf412b505f901e067e499882e833b067c005819ca0bb047408d874ea0b70d441f8505989c614bc2a550578e8e1d342dd5055807a062404550538d1a139c81c50518ece0e32827c051090e1404264504d84f209dc16c504b8f420a7c36e5049832213cc82050478e22411628086dca06b0a6c81a504380760b4c28e80bca073013c81c5041809e09ec045503f823204fa81ec4550e2e116281dc119031204fa81cc25b005a133281bc18d041540d63898316a0670144273808aa0631e7c3c0874ea05f0df41e1502d82320e0409f502b817202ec814c6f705b1409e1f281a4a04b13c435640b9807602e241cc9331071407e027901ea04709dc027821b04b5408617e901ca03f096c00e808aa03b013c13c825ca03701b425987eb114b24c445245438a86022a80cc79d0dda1d7c3d6501789e2022a80ac9350fd221ec48c83d70d821ce2809c6b10d6e1ce41eb891d125221fa808c1170289403e03f85eca01b1c6429b500b928621ea2a6c7e31289151e2a380830a994026260802ea00f0a6c06e8318a00b0ea423a500387e60fd43a086cf0f6540063f388949fff12740174ffd84823fee25386789ff31d6c374840f0f493fc61ec872d1fe13fde4a2887d927221f27fac34707ad3fce3ce87b29fe30f6c35b87a49fdf13b43564fed8d8e25141e3c93912090f161e3808507893fae3a986e70f493fa62e687711fcf1d5c1dc878c9fcb1e640ca83da9fc70c84385843908e61ee47f0c88d1fbf250c4a04fdd8ec21eca108c7e51295083e107807f04213f6e03f80850681) (ReplayFast.packedGroup 6 0x6341e5520f8936162a906c07f0aa1482e1a8838ca4130f940d451eb8c7a47aa903c18102bd481612086f10cf1480e03f85f4a4030ffc14883daa3ff1c6436e51fd91be21fa8fdc29f07e147e61a8874ea3ef0a9422e409f813e039a8fac29f20a547ce15491f18556170a8f7c099017147b611a82d8a3d710ec86551e9890a12a28f3c7810e1e1f1a8f2c6e9081a1e928f1c343206147861078f28a3bf1a6c2558690a3bb1a4434b86c90e26475685891d504ad476e2e38788a3b3217c3d251d7843e090a8eac21b0ce5474e12284ab0d31474624084c8a39f1e9487f83d8a39b1c3c3c084e509e61a428e5c55f0b15034e15380d30631472613e8256a38f06241e151c586ea04fa8e1c493114601b28e0c91f0f1246fe476892289471bbc2518670a37b0a9418e51958dda46528ddc09d01bd46e63f18924a36f0a041e551b5823e46ce0c1815ea363159c01584caa35f0a7c1fb51ad85121ab28d5c31906360a8c12d51a9831204fa3dfc2a507e1111e22387bf11a9469e04e80e6a34b129c2c891a3a0ba04fa8d0d16d1f1d467e120838aa33b1f7c401519b82a6466640c87e0a32f1d9433851958ebe19c28c9c4a70abe17743b2858aa323027486e518f813a03828c6c27d0629462e38b90c4a3131c5c3e651878dde1d942538670a2eb1bb4838517381fa03928a4c7152189451637987aaa283041c106513d8ebe44e637687aaa23338bc0dd8e12a1db047c0af45678b7a16ec2b3815ea12b182c6705077850e1ab2839c7150f8d419645c88c10b4940be07d80e4a05b3d8433e8fd0a057120426650138fba1f827fac5cb0f113fc63cd91189fdb1e5c7f64fe385020f224a1c04b230d24e600f913892670c8c84a4931830e4192494c03b20551ace3599012924f1e547f849218f2e3f8a48fc77b21d924663cd8ff4922b011489e49138cba4522485c04f2289242614291408b2b00dc2ca490783060f0a480c70120ed23fe21e907291d31e5c47448fd831240b247dc281205d0f6e3cd83da826300d4098467f8cba19fa118c037046108b601b822c845f00dc117422b806e08aa24ac0390929124e01c8492892f00e424b40af806602ba058c033016102ae01980aa815b00cc05640b3806602ca0a9c04502a50546022815082ab01140aa414f808a053a09ac0350269032602180c8819b010c06640cb8086032a068c04301a1033e02180ce849f011c1274251808e0942126c047049904de01a8136893300e424c4253808e094a099c035026512d602484b4896f012425b44b3809212ca25dc049097512e602484b88f771e5c3dd46818cba1a02428c93910a122c649c88b08fe7250c3f948ed928623b245fc943117d21be4a1886e913f242c44f48499216212241ec90b10791ff648587fc91d7242c47e486192162182403c90b100d22ae48588aa9153248447d48479242211a40ec921103920464908810912f24844544877912e21da436c89710d9215644b8854918b23ac46248e7922a241a472c9151225237e494892690d324a4434488b9116239a451c88b114523464458900915f222c468489d911622ba44cc8e511fd218e472886290972394425483f91ca20fa3efc9330fbd2216499889c904f24cc41347dd92621f72421c93111bd1fd649888428e73247c39c47f392321ce2363c9090d8d11fe44c847e80db1fd403647ed8fe601b23f5c7ed00d91f863f5806c802f1f8400b47df8fbe005a3dfc885112e25343df48d58c6a111c0ca83d90e6e1e5c1ed86c50e661af43df89451272235430050cb8f2e432a1ebc79b07ad0f7e3cd83de87b31e6c1ec43dd8f360f727f5c7951fd51efe3cb87be8c031e6430050ef80a245d23fcc04d0ff1437602590eea1b31c5c86e50c58f3e4362833c27720cd41a602790689fbb1e747ee439380a20e4a843c719210d427602690c4a1371e7484d505b8e124272829c7a120b540ee01e903aa08709f4829503f807a40fa808c1032085095e027825684b3013c12c425b809e096a12fc04f04bd133602884cc89a3014426844cb80a2132a264c0510991133e02884ce8f971e7c3e547cd8f3e1f323e3c79f0f8d1f3e3cf87ce84bb013c12e43f98f420fe23d7c79d0f5d02fe01d80be817700ec05d4145807a05120a0c03d028104fe01e813e81c7012c07140e78096039a7fcc03d20210586026816082c701340b14167809a059a0b2c04d02c9039602580e481bf012c06f40e18096038205ec03b0179030601d80c0828700f40a1415f809a057a0a3c03d028d090e01f82428953010425443f18f420fc21f9c7a107e50fd63d083f487ef1e841fb4de58f2a3fe23d8c79d0f611eb63ce87ac8f571e743d542b5809645ca158c2b5056237923eec7dd002d461e06f80a1813e028436e51858b9a3b228c1c69d07663ec28c0cf911f1a1e1c7b7517fa2fe0ca41968bb4a2ff316c1908c08a2fb0aac154917b8e9e45e62b28567005d45de7a58f6707323aa245ecf231f3211c47be42118f2e1c2429487bf042222f28b9c0fd0a5a45ca8bac52b090e132a8b9c0a101c145c6025804f062d45be02885bca2db3ebc2388f34a2d739341738f5ca273009c2849138a2d3189430d8d2aa2cb063c10a4ed7a2ca2bca74dc191078538a67148e9b038a3b5a8b3c01f0042069a8b2cb150c122cba8b1ca5f04022ce24a0c65d0e0e)) (q (ReplayFast.packedGroup 6 0x407419d833f055e0224042826104fe02cc2f98f450ff63d849a1c219107608b299ac9c126694cfe0c682149ad316743c3867d1ad14cf627384cea3031cec3a2858ea22b020c10a4be98e2e114c3e649c1819a479c32391150e2a41cc3e6873b0e8a2704229820e96ab2d542e785cd17c52d565f485c917e12d4e5a985cd16a9441e37b92549383041c8c083291382441c27886ad010a4cf2883c1070c8e441c8908fd5267a02140c6818104ba460c7d68ec91ec2185c1cc8c1ea67b191c10a5107820e021c04484e309de084c1e58fd11faa07848c185a31d91270608386471382441c2a849c1820e191c29c850113821ab404282830dde084c33c81e3205614da4e0c539020e191c99e85c7020e48448c185cd0b9227044df8c410116061c2c75183983a311c8c18c4aa303041c323934322424cfc10782151f1e3e340f08085031a3abc12e86ad1ede46042cf8f510732335a9a1c087011213c427184ef0796097419f8f911f123e348c08f511f1e19f42ce8d68a667228c40b5121831e17ca88ac1070c8e153c883c0870429033632391490f061f2c0669115020e07842a784e3220d314e44684748d3f00dc34f9120987713cc35648fb83220f2a066d333065a0cc4194918b2292191c2a3850b266e23ec79a8c3b0a9e03f40818e2f1bc6023c05787f71002032431380cc98773cd427884e309de3cdc79885bd254a3c743c38c530c3230ea99bc0890102153a47dd33308e211bc10086472292151c196833106520c7c86286d50d92462c47d854f09c613bc2de92a522da37d63268fac91f701fc08193371bea023c6f88df314c623ec16d533781fa192c72b4df58206142c0648803225602cc3258df4a6671e0c3e5918b2292191c2a393310a163e3c9998f8d09de153c074810701fa040c7898e3d1bda080404780ad0fee200499b80c8a683047c3fc533f820a0cfc99ec08504294cee07f9164a67313643f753378652191c99893331f1a13bc2a78107266b192c78953338c8e171c3268f13222a041c0f0854f09c616f2998c1090a9e4cbe044833ea65b4014864932b8dc21d6c20587a4a653239444953278dea4c963b18ff2a647145428e86dca64305dc08685a102a50f0603080630f0e0f0298fc57d0b061d3a989c16b021a074c099931301954c7629880e2a63702043565319824a025c1f381aca62f0d541e453158fea093a989c81110094c4624084a923a217742a4530f8bda14ec264530d824a1d3a985c10d02654c26099928912294c1e26485410be54c16334905ca60709dc12b53018a62133a97fc58502814bf62d98162a5f704640a052f9821e04ca97bc09701754bd62fd92daa5e7028c0d352f180d201ac11792ed026d4bbe3fa8836a5db20fc40a52eb8732086412852e9811e032c05692e7a256200a972c13125120542971c3630262204c3fe883d015a003411752e1898e1ab2066c08f01994b7e2a792dd80fe17ca96dc1110336054440e8828a5b3025407b80e08f733f7c80587b8a5af1e6c39788e7110225243dc472f8e5e1cd496ad08d25a73fdc1eb52d18132040c05d5009a2f24a8c2dd815d20114b3e8609286a59b0d141d48368a597183457552c9837205b495a8111100a20740a852c7843208ba873c04121cd2f061ff8bc0a58b115c06e8458a587237c3c548c5918a24b26a5c5590aaa352a5eacbd5081a342a960c7710b9a185c2d252bf8c2e3e2a95ec7730ee2336295dc7f312454ae6088814ea56f06241bf83cca56b024c06552b384ca094a958c18907214abe2bb813288b703ec181845b12854ab641f87eca557021c04483caa53f020494f52a981024a9e03f83cca54b060c1e54d598dd21d643d24c8b991632b43ae8d5899171d543ab8c8aa54745e42df509f8eea42f484f8912a5431d1c3a685bea53f01fc1e5529d85260bca815c4e120554a6e46f8946a5330ff42048a68894719c4251902aa52f1034200840b17714a562aa891aa3ef0d441fb91f707e54a4e0c58146a5230a7c1fa528f863e0c5a946c0ff01814a2e0c08164a513203c40d52878e221b72942c097034d4a0e04e81a6a50303dc060527f838a389a93ec6cf07ed49ee13790e2a4f30d1c1fe83d8a4ef01fc19f5275854a0fe2939c4890ad149c63858c56a4df1db43dd4d6f824e15a401381a69aa7354c69f85cf1add354e2e685c91aa549b608f8160a4d70ea4934c3450741499e36a83f8924f100449352658ed21d3a931c7110f0a131c3485261889623a292fc3451239497636283dea4b71d8c3d6525985360c6292bc7670e9d495614d86dca47f1b9c91f52538e2e113c3e7525184820e42802c40b2009493e1d9878ca49b0f9c3a7524b90ee1ce2363c7e70d8d467e3b3919ea49345f41fb521d8f961f343a3921ca48f1bbc3b38670a48b05fc0af5243848219ca920c24b05e148fe3748bdca20b1df41258941220a0e7a91ec65d0efa247291dc35107e548e615583f4a46f1a6c3494ffd8eca3ff291ac8df0f1948ce063870d05e548c6841911107e13b060d881b51d8148be04480850be948b60a6877f21bd48ae27e80c70e1a14a2914c34907b1489e0c28164a44b21b439c522384f60972910c081010a083290fc69b0ce5487636a83f0a0971f0c3e090a72095486e22c8f9ca4331d942c752178d8a180290ac32108e5484e2af858ea423) (q (ReplayFast.packedGroup 6 0x1e1434853898bfe2a14851c6ed082e3fca35ac6e5214517fe37691390fa22a6c54b876d152a1bf4217908d128a21f44a388df129223949c285ff0d361e2c1dc8a810d6a3fcc9cf841927111ad689c8a950fa22a6c37e86b50e3e0cb453184191fe517fe89c87d115362a5c3b68a950dfa10bc846894510fa4e843628ff307f617fc1ed53a1a2721f4454d8a970eda2a5437e842f211a251443e894710d24e147f983fb273e0a44531841915020ee41a3939d06d14e7e1fd842f25ae0f5c372834714c6106454043d58d820f5448d539d845219ca9cdd29b21194e66540833b07720cb41e28f6ea72f0ee41a3891b124a1e2a912d2cd068a48929c9c3450fe53f062588fc0a5af1bf421792d6a70b4e143769393152d4e560598a94a7271d443ab8a811fe60fec20a8419152a2a14531832d15064e461d9842922a24e3e8a58472a71b0cb4239538b85220f5a9c2d38515314e261488a62a70f1a6c18f871ea70b1d4c54b53838d36461a9c0c43515054dfe3e89070a6fb186c547535d8ee62a0a8d7c9450fc642bc1fd895f12c2154c3a6855f151a2a3c31b84fd0c02064c8d78a8123e23ff49ae51f18e9a4d0c8f883f6a35f0fec2028de5150a46bc5314ffd8dee3ff29bdc0b7067d4de63a3838aa6ef129c3778679070e164a9bac3870b194dce3a383f6a6e319ac2c8536f84821bc416c52c3a586251a9b6c55f0be54dae0c79140a6d3239438f53678ef22a0a9b2cfdf0f6d4d8e3ad84050f494d8684b87b6a6bf181c547535d950a101c531535b894e164a921c6f124854d662a3855101fa14da9abc65504194c3e98784a8a6ab00a4011815925454a1e176824c84570d8c115504f899a13248279286a6a7058c9a8c12302421d3a9a7c09501ee02e405d92d901be4d362808719220d4d2e259880b913a202a9a4c2a304aa1c4c18a53458af2043409a534386ae0aa41fb531589aa11ec09993330925460e0c38140a2db19f412750b78de219ca816c18304f60f22426c67d049e12e444e884ca03712a437790449e8f17ac2fa8085216e1ab279bc52d0cc61b7229ac6850a6a132a796c6890b621332795c0f1006601140868ec98fd637d640781329ad300a401281ac9977063407c90e6971f1d9c33c4b6d913a208a4e0c57908f6124a3f6c07f01751a7e38787ce84071fb44318332819b10e42158431197502ce4e080b30406021c04480cd1f1e0f2c8b640cd840602240438083138202cc79a8201019a0cfc38b8be907961f340b28faf05fa3b347b1839916da2dc42e684ef1fa9080e4e080b31e6a03343cf864704063e3c99a81090a9e1c54280869f010a17cc5c5c64f1fa91a7e19f91070681165602382190d3e093c3fa88370459080e4e080b31e6a081410180cd23ce0ca4197832d22da11bc8d68fbd1fb20f141ae837d1e8e00dc5c58f6304f640e412d8fd3042e012426c92ad0b292e2e02382190b2a1a7c5a9d315106d0af624988a30ffd02ce06680b31382192c15e832d23ce1e7c3238b8f0e2e43645f487c70e7635a47988b53010201fc07e8b8b0d5a05947178ec91e6d2d4e323854f0aa214048838b530c3a188c5f54d698be601fc0c8854f0aa23c74280914508d6441c2108f22971f033405983290c960af44e091e70c8e2e3c2f980850322061412e86ad1e3a3a8c7838f370732309c34e8c22971f19247984b8b8c8e020403f85f307962e3a15ec4d30112021c0598331065e270427784e309d20af41e58b8f08e23cc47968f2b171605f4024847b0072406a5c7cdf51e392e2e798859d1e590af62788089010e02cc19480cd23ce187c3138619057a0f2c8c142bd97d22e1a059c9c1019a479c059861f0c4e0af40438089205a2fa45b68b8f07962e2c1d9869d09e23ec215ec0b30a4203348f38647099e153c08480fd1f12148c71e40b393820334059850b1ad20af4816c08301120cfc789864d09de3e326b4c9c1019a2fa49a1808701120f2c0b284ef09e2138c6b48f8d0c9a3c4a6b4c7170f9a2fa48f3934505fa35a43268e2f1e6e3c74764cea30f0e074c2cf8b8e9ad33cc47eb8ec91fa208048168d68a68702cc28589c1019a0af632382bd266b04242a842bd8c8e3c4c326855125ba3e32059c9c1019a02cc32582bc9e8b040c2a742bd8c8e0af47894f03811202142f94d698b462e2a15ec10123ce1e7c15e8e2f1ad21c5c5f487cd05fa0be478393230aa2021c27884e309de059479b8f2d1e623a8c33e859d03a62e2a6b4c1010f3e0cec19f9331057e022438a93230aa10af63cf934506764cc416782bf1e0502ce4e080cd23ce191c05980e9040a3c4c6f180eb1c5e4d1419f9331011202141438279050a14c42f98f371e0e3c747968d691e6102ce4e080cd266a02cc3258de31c5e3d1478e82bd268549de0429276a687023c065880510062074423912b015e0abc19d8fdb05c61c5c5f481650f9a3a8c17e816f1e0e099c1cc8011829e00441264f45811e0a1415e80cb100644ac05782af1fb60f2a15ec1af039a074c76e909d1d4502ce4e0879f0c8e03ec9a2833b067e0a140598df11bc611b46f982cd057a4cc4781c52d0e2a1b72059c0fb268a0cfc13c827f04c20cec15789c101661fec7a28f0326863c1a9a3c21904593d1607d9345067e022406686470c9a3d142a753458e2e0c0c3e64f4581f6479c38a87cd0606) (ReplayFast.packedGroup 6 0x284c4e9857906c6393c3378e30a7cf0124728818509ca17c2893c0471c6601247288d9b224e06142d984e527cb058c01593510d1e13329efc68f04b549ce0c081e102ca057c09093e2897f011c71980491ca2366c25f825b0052088c4a8d3e302c512fe72980471c660124728804d1b361a343478e5926a21e1c0b18951097e022a893d2731c5e060472980471c660124728804d1b364f94346868f1cb24d440b1815f097e078472693df2422391423287871c7a254489353e5808e38cc0248e511b364f9401580290242096c9f1808909994f960c080471c6601247288d9b02c6057c9f181e10446393412d93df84f209ec71e84651c8949ce0238e33009239446cd92a527c64f7c347935124e61d3a9f1c5b70b721d3a952c0471c664f8c11193e5254a39129f2c47108ce38f48308e4ca7c709e413d8e3d08e239129f0c82f101e04c29efc0471c660124728902b2046410c33b5039810e021481c53dd822e05fc0b153db8c9a395a9ecc21b04854f5e3b09144a7ab040405c53d384f20a1c34b52c18ab24b029e8c35705520fc29e7c187027d4f3634c91c90d214f2e33c82830ce14f2637b82dea78f062c81f5367809a012c0fb53658ab2180291ac43511d20ecc91a8946a4cb1de484651e3a6ca248a0fdc1fb152946be20a9324a1231e145224a89900e20aa540c41524b529162af926492c347643db47b395221ecc547491f8cba247a0fdca8f148a25840fd91af15361c54544862b150129164b081fb0e8a46bc54d833d148a18bc540d1e3151925860fd87450aa646bc54d9385150224ec46088df12c22a2438a9399148a2a0c54b877307661e2c34d869d1526498c3488a8d095642424b0ca81126a234c49d88c1127a23949b385ff15321b840fd87450e9a154c8d78a9b12be258437f84fd0c02182c0c98a8b0abe47cc54683f908a22a0c522877f029a16ac25584b115261c3c348869b0e392a069b385ff15321b840fd874d0e7e46bc54d938512be25843d091e526561e94305860d14c62a041fd8a8b150e0a7c37b90530abe158c8f88451151a069c5418167148a00940a6904b1d994d9e9b38a96a7331c5419e5367952207ec8d78a9b27322a649b38a8d0ee217349e393c91512257c4b087a10c0618145458a8723e61bcc82253c9a70a1bfc301860515162a1c9c186f31fba1e2420b892b14c6239435a53c78ee24e1438a870f15124704549536783f6478e2af93cc83f72a3c8f18a992732478c54c8a8f0c1a182c5438a8b27064d9c54991af15361c3c3c091e315322a5c0fd8a8d0ee22a3c9c2869f067a291454193c9076640c43c593cf124a2a049dec7e326554ede8f290990d694d9e8f18a99152e07ec5468a8f26ce4ef454453678ee24e148e0860d0c16171c5438a8b0eca4d9a9ccc6071521478e8f18a8f0bfe2a449cc860521362a1a9ccca9723c6105c20a939914c5478e8d78a9b151e07ec54685ff152215643cc9385152e1dc42e693c70f4e105454083b90f1a24ac49288e5276e1ae437d891b23c62a4a9e3c5ff15222a3c3018a8b0c0a1d847f986f3150d4d767c084631ef11ece3038a9883f72a5c0fd8a930d3a1bec8d78a9b0f064d74547938515064f1c3e787cb0d920ecc3c5892b11e6239433f86b50956298c2dd87b315321f6c30585dd15154f1e5418a9703f62a4c34e86fb235e2a6c3c1935d270a109c22883b30f1624ac49188f311ca21bc33f86b50956298c2dd85c5053e05243fc83a106b2047c1a283f708262a020fdd1af15361e0c54b935d151e1c3c34f833d084e291454193c70bfe2a649e4903127a22a2431993cf15024cb40fe81fb27954f4626392632776171434c87f904fa00a412b53cb952e2a0c9e783c527954f3e3b493cda75e2a2a9e5ca9907664e1454083452656102c49d8f9710d221cc46f8425259a0e7c3c582af0b2b09bc2ca53c9952e2a0c1d9842706a20fb41f08a81078a4cb42058ee9036e3e5a9e3ca9715060ecc52291af1536479c5478a910fb6083c30e82011e360f141a8876320614f160a68e9ea3831bfc32e869d23814f0e0c18164a78323b449a53bf927a4d7e472871ca35f2a3c9af8a910bfe2a648d793bd8c1a14ec54353bb898e1e142dd5367894e162a8adc77722b546be9af8a910bfe2a64370938515124d9c54793af1516157c546905b128a46bc9dcc7e30f4946be305860d150e46bc545537d8de20b729b3d35f152217fc54c86e115124eec37e9367152643c44a488e527721c729b3d35f152217fc54c93bd15124d9c546877720b64df45458a972782162c25393bea7834e144a388df0b8e1e2434d9187277f2a1c3068a8ea6cf1e843c2874f06a20d649b38a8b0bba16fc2c7817f027d4ef69be876515154eee3188a8ea7731a7454b537da75e2a3a9b3c5ff1532182c547535fa6ce1bf49be87b726be2a644a488e50c8e1ed43ec9019276f105c8798a62a76b065474853b3a21225348464ffb8eca3fea9d8c43521194ebe305860315224eb62ff8a98a7570d5482e8390a7531d7c7f945ff8ebe17fa9d3d08d0d7a0f5a9d2c86911be24741b5856f0f1917fe2ff8a8ea7471ad49d0c78b2713237c4885155865a0ae289cc3b922a917fe89c87d115364e0489c8a952712298c1968a970fa22a6c2ff8a850dda1bf43b6908d129a40047f983fb082a11cc1dc8a80a73f)))) (q (q (ReplayFast.packedGroup 6 0x36bc0c4905d0792517c9ef8f4aa95319347bc54a78ece0f12a52c26111f5528e0c884f3294351b42f9549993e2090aa4bd499292d527e010801b09d24492a4ec0ff0175526e2ce8f78a93309b479d82751ef636bc130802904ce3d2c12d868b2925525e7b3818304c20f2aa3ed47d1c6d52560708e36a92719a49a8424784c22064452810b005216840a984b90cf6091ca48c25b1e95523e0dc81b31d52047c770548d8ad615e42548f72a917120427084a8a9130244056548782e606f4a3954858f0650a2a41c16d036244b40a854158512022aa01c16b282a500a936c1d924d95206275808aa8ff023c07580caa8fb0c347b8547b84c20ebc47d8f66a8f3139426454779b5e06bc0dc9475a69e38daa39c10d20bd51c608f8162a8df025407b80baa8db194c7be546ba5b211349fa5469850640caa33c7150f9951962d19308a8c713bc32a85f2a8c3003c056545f84ce098c7b383811e7524a604b8928a673012499c435b80360084045421f843e0d6a1c1d05d02810dce1c183730e9d0af6009800b0a1a0af4056545d8a1a02b2a2dd2a922c9516600580aca387012423d91c28287050c1ba83850e9d515e0de9152a8ab1c44349545382e64be2a28c1270359513e1bf903aa89b026404d86dca8970bb406453d984ee4f62a24c1c505ce0322a23c081011202f401384a8a88b071495a4ec9806a3b22a21c1e923755106166833aa5ff046497f543f8ec21ebaa1ec18524d950ee5278a550c622982a1cc0f7017150de2af85c4a86b00ec07f808aa86714b429986dca86313bc3298550a85f135423d84b3285b124ca15c885114d50a638a87ce92330ff42158918a84f1d4c3d247b9885e0a443dc53278ef210d41d4911b21193b5e20c9326860f3b5c18394270c2a2ba2a13cb0b060f182c3068ae485f70bec18386dc9383134c041889b1382142c05d54258b420542a11c10f06c604c2057c2b3015d444e03f91129197081c46585d4a4f700dc0b8804509be49eaa10c16d022206c4896814ea83f043c0bb8577283b04cc89f85d4a837009c071500f8106403aa0cc263258d505e14482810ce54c260b5810d03924c22a0ad2890265504e03f80830be1417e103905f026550460849016a81f13c42a5850b0929503601c84db21c5502e04980c8a8130b6416f81010175501e22681a6a80b05aca01c10d029d500601f803b05bd4ffe04880aaa22b021c88a53fd82fe045c0a052b1830e03fc10a4887878a4ac41e548119022221a9fdd29b21794fe600f806f01754fde14283caa7eb025407153f387220f129f8c81f02a14fbe043808907994fb60c081e104154fae58983b915494fa60c38146a7cb05c42cf914382a2450c2ea53db8232051297ec0eb21c527260bf89c8a5bf03c404881b10156067e0cf8206a54b0ee45555273a0162192921c0230175454e0b68150a267227c40f5127817640e6011813ea05b1df421889410496454a4b1c96312ca022a72ccc990752338a728c4ef25bd38c60c481469b3713a4081851b0aa128fe3fa87e094630a241e14a298102085250bc4f1142704242a749d3885245448a5847692a31bf43b6908c929f1d9c9214009808a002470947f18fe2175225fc6c90d9e0c6202bc4d708f615e425b85d700ab22ac46640099b36011c71980491ca2274c347800926a201544f18e5280ab12fc0238e33205a39146cd80491ca2274c347800926a21a3472c867b00ae01543c386a711d623344a7895102c52816111835a93e31bc433849d3808e38cc0248e511b36274c12d8029044600249f1903902c500263b2800893c7061497e49d3808e38cc8118e3100923944044808513a6394c2d984cd0056058a4e9c0471c6609ec722827d1cb2021425f878713a60d8c6fe89c9822e04fa25fc009008e38cc0248e510292366c3b484bf0b664f8c729834304460d444e4825b04be09f413d918b1cb239143c389e313e228fc518877908820e9489990bc9393012472884bf008e38cc2d98e531cae1a3426391e71cb2272413d8e450f0e281451f8631145127260248e51008e38cc3468e59097e479c4e48d9b00121da49f185b31ca64a941e58e2f1c8a49cc3c38e4d13c610d451f49c99b36012472880090ed212fc9f18181254a38ba25fc0471c66012472889c9097e060c0c290391c8a394c34687871cb12726004835d0ad6001c02984bf027a25446fe88c9101e04d225fc4bf00121da40238e33009239446cd93e492a300242b5805300ae06040c28e2f1ca64f6c2ed494f801215ac0248e5100a6015c2cb85b30bae394a25fc4bf0092394427284e1010e00243b485910abe158c0b144bf810e00243b480491ca2366c08b84bf1c8a0dd44a844bf8012012472884e50112021c0418769097d002689380491ca2284c2d98e5327da37f40048e4f0ece199c9f48e5880134fb46fe93ef0092394450985b31ca6395c2cb9127008e38cc2bc894f001227249f5804d0c9a38bc0c081070116410413b8e4506c638c2004c5790b2e0024003805300ae0d743b18135142e204c40b889f115e124c30985d4a7db4fb489353ef8092138c72853ed8ece3fe29f5c00900a6015c2ea849727cf227c4664a13a7ce394c0248e51008e38cc8218e5927d6058c0bf81831bfa39143c3857714254fae89381171bfa1d9c9f4d127008e38cc8168e450f0e) (q (ReplayFast.packedGroup 6 0x139c3358f7304de136c7bb8f7907923c2c332903303221fb4410884b092238dc29884cb01c619ec34682e31e9645dc129449182d6136c7bb801b021600ac7bc84e707923c2c33290330fda207c403881b1e5a019401180291b5e12446f490110a6a1484295852f288a1b7477082c3024e049492b82428a6b006c81984e7005614d2248c08f092119960de806502d603f40818e371bd2023c248882f1006206c10380cb0c3e515a248c0652256203c056849102650f260c7810706b509be0628f7509ce39b40b58045006a015c015826f1e5a199403f80e90fc220641e48687020e3c2a1e4c0230042006c0148daf294645e41b983c88ccb05ac022803500ae006c01590330fda207c33290e28fdb063c78581910d0f042c7bc8149037a515c0a78597208645da332c18f1e16139c0768e370a6214d626485e50a9d09be0628f750cd63dcc73680291eee15e413782430a6a3d9c34386650af2139c0b58045006a015c0858023005636bc3f6849911362214451881911921fac40b934522660b0c05d904f0b2e054c1d685d6a26737a416e80eb05364c7471b47ed8046142c05d850d1bd11a1e2bc816b008a015c08580e91d9114d6014824302d6011401a80570a6a01b445184990a164a9c0b580570046006c81980bb031a37a47958f0a8a6b139c00d802b1b5e03a4819818d1e1603c40768de91c6e0b0c2988535096b4c8c2a5426f8cd239b40628f750cd63dcc2bc816b008a00d402b802300360d741aa8241268a0e34409889f21c61264074850b206602f40c68de901e23c2a062ce6d075609bc7bb811d0b4205ac022803500ae042c011847b0af2125c44d8885114a206406287ea875f168402280570216008c4068813114a206487180c5896650940748521018a06bca4a426f875609bc73684f30cd63dcc1d783bb8292008400d802901d2022c0c8818f1ece45dc785839704ae03b4a3e43af88f605ac0228149006a015c01487e100da22944518495092e142c2b583af0776096c1e59176877713cc33d84b70b2e17c21d7c4f3029201fc0c8917704b619ec25a85210a950eae26a811c84df39b40b580350cd63dcc13785a31ef109be23d804500ae042c0a9881b103e221445590e3096603a4290940e823b19ac7b9405780d6525c754811d1ece09d47bd805709ce13cc2768f751eee3dcc1d78e6d28be0eac13743af823a3d9c13a8f7b04da3cec1338f4b04c200a46d783ae80af04747b382751ef609b479d82671e9609840148daf00ae0ebea52930480af04747b382671e960984014805704b509be2bc847b264244cc24b4057823a3d9c1368f3b04ea3dec3358f731cda099c7a594971d52019c33d868d1eea09bc7bb945f0b420eec02b426f823a3d9c1368f3b04ea3dec343866b1ee6099c7a5868d1eea11ec3f6868b0cf619a4a4b8ea900c636bc13785f10bd6063c3238f0b262e1d3c0938ee1075e508298bd4971d52018c0928ee128f65082137c11d1ece09d47bd826d1e7600a413086650cd2090c1338f4b292e3aa403580670216008c010801b1b5e165c8bc84b704de1d3c44e82dd024a208c770815103623c2c834c18f28691fb608e835520a11a1e010801b0052008c2e18e6d023a3d9c13a8f7b04da3cec1338f4b04c219a4335859104b651b408e8f6704da3cec13a8f7b0cd63dcc010801b0052008c2e1856b04ce3d2c0358daf0cf61a343458f750e9e11ec09284971dc2226c45188a5102e12dca29859722423c2a137c0290536095a123c6870d5904768348f7b04de3cec0148261048e090c37882691e96095c14d82dd023a461c01187ed0785091e130802920d23dec1348f4b04b609bc79d80210036008c08e85c30ad6019c0858daf06ba0d5409d8373212239b434781351eea203440b88af048e3ddc0c8946d238f13bc2f942479032525c754806b00ce042c12350698042006c0148023023a170c130802b1b5e471c73690691eea139c9f08f4b04c63cec98b876906e63cb49b853179d3619a49b851c78276471a834d06906ba0f12834c12b023a15aca4b8ea900d6019c130810b026a203440b8819115e41a47b993171eee091e2d08247284a17543138f78a62f06443338e9b262e19ac1c850698216019c08e856b026a204c44f806b08f6125a08ed4971d5209849ef8f75078a0d741aa9069023a39b4a5383910cd63dcca56945f88f601ac03393450af2204c44f8496823b41a41e2835504c200a46d7811d070a517c3a78f4b294b1a2c12d546183b64d3a834c02927be41a41308f7b04d23d2c12d87850cf60f14a4b826f1e760e047368f751d5251847b994a5295b23ec7bb54a580ce168402b85790d4634faa30cf7b04de3cec1e2824104c20f2c01493df04c23dec1348f4b04b619ec1e2949704de3cec1c08e6d06ba3dd4754806b00ce018c085802b010e01fc0c884a91eee142c2d094a51bd204c44068813114a1ff4a3084b6a94b008c05c53e7a7ce1752a15c4b72856125a834c2611ef609a47a5825b20d21a429f0c68d04b54f7ea4b8ea900ce018c130810b005236bca528f77294e4f7c7369211078a3c2c1ae8355072252b47bd82691e96096c347874f024e52a477081b127c2081aa56d4971d5201ac033810b0cd63dcc2bc9345101a205c40c88af295a454c10085d4a95b525c75494ab8b3e3de29efc2610052) (ReplayFast.packedGroup 6 0xebc7b985791d9252ac0998817115e203440c84df0bae24542ea878703fe3d9c9088f0a875f3aa40928f7706ce39b408594ab075e3c2c2bb8133101a20641e48914875f03147bd81251eee137c1b38e6d021600841d78f7509c212d46f49435031a15dc7b387870bad12d61d78f7509c23aa402280c51ef604947bb84df06ce39b401a8057021600ac44f8f67031a0d6c07480f90fd63b2471b912b0969227e26f810b0f0e15dc2ebc133227e175a1d7cea9024a3ddc1b38e6d02160ebc99086879036203c95743af9cda03147bd8367024a3ddc75480450d0e0ebc3c78de88fdb2274036478f804612421d7c029018a3dec75481251eee0d9c73683af04ae1e3c0758e37293e0c340c68f71072e3d9a3c7c04509be015c08585771d910ebe1d7949e8d1f19ec33e94908d0f137c01a8057021600ac04180e901fe03e499c8ec91bd238dc3fd84b5a91a023c256c50b0159124628d80ba861f438c4198206824b0c3c7ba84e505c23c2c06280230042006c015812501fa14c404584c90996038c0c885b10e263d9c349830d08ce3dc2092ce6d05c23c2c1878f7509ca0d9c0628f7b0042006c71b8491011651b40c28f0b1c6e03b4a4780431ef239b409281ef22ad04960c88f67030a3aa42728057021600ac6d78125095a15ac2f08ec92806133426e91771ee61a3c98f44ad824a049c7bc803500ae042c6d785eb0b2e16c4a2b874f1036207c40790e3026213741b18f730cde3cea248d46d095a3aa40818de9011e01fc076948f00563de4272810b096a148426485970922515a25ac0cb262620142b5881d201e165c48a44ad80fe139401585b3260d0c3e1708f0b06ce03147bd8e6d006a015c277830f1d52047c0c28ee106b603a407e93391c6e2014a478499a56a0eee2918f78861f008c73682e11e1613bc1b380c51ef6015c0858021003600a46d783c9093203a407883bb01da022c6f4814f1c6e0644410881b1ece212c407813106ba0d8c79d901104860b0ca1993f505c612d418784ac896b13bc25a449985c23c2c1e48e6d018a3dec26c804906ce00d402b810b0fc2206424c814e895b3d2c33e82528933012402b80c51ef613641b38e6d006a438c409810b02620d741d48e9b1ecd0f260de8f78875715ac2fa43679cda05cc0bb8f0b1eee0b8627783c884df139433240c59cda008413780c502e605dc78582e11eed031613780c51e7639b4010801b06ce3ddc27983ab0206022a248c81b1032203c4168133040e15ac32385f4875700841708f0b09e60eac01a8057021600a40c281911d523d9c1b18131101a204c4008819107a1a1c2338f751ee2124424c83bb04ae438c171830d1c6e523c06784ad122912660858131101a20647859477029d12469638f4a86cf09bc736810b0aee04cc409889f06ce142c28d8f7309b612621d7c181031a45da1b3c26f0206490a137ce6d075637a41d7836709223ddc0bb84f1021604cc409873b00ae3cac3f6835b1eee05dc07880eb1e1638dc0c0818d0f1e09bc7ba4f2b821605dc09988130756015c07487eda81a199c7b94491821613cc3338f7309223aa40b58133101a20643f694a10b2e0f247bc94571e151fb60b58057031e1fb47858f7509aa3caa248c4f30756015c08580210036061404580e909223b2426a8f750ccb16cca50449189e605cc1e48f0a86cf39b46d7836702d605dc0ba8ea91eee3d9c248935086cf37a41d78e6d0216008400d802b02660d9c07480f101d63c2c71b84f10792022c7bb8181031a09bc7ba85310cca1e3a137cea909e2203440c80350216008c6d79425264209bc0d7917708f6038406f824706123cdc7b9478f8042006c01585310a1f4d5426443679bd20ebc0858e6d0756031479d80570046008400d802900563b2426990170a160d9c2e384db1ee612a42e1858e86cf39b40628f3b1bd20ebc80b850b0756042c02b8ec909a604cc407882f101a209440c869b00563ddc7968f73095251b43318fdd0792143c785904f0e8e1dac1c8913315562ce459b836306ce509c8dc878ea267192c7bc504f821636bc9a8931f1d52049477080910362066c30282069e5b134c085802b1b5e13547ba8f2d07924d447858f791d521a1ca2b85972945405e1d5810b00ae3b242698133102620f43fe8021003636bc056800d001e02440478ee11c6e047c09381251d521d3c80b8f7701fa022c0c88f6720670d8c11750178216015c76484d3026600d4015826f1eea14c4332c68909950ebe73683af0ad639b401584f30af63dcc33384a90a1613cc0628f3b1cda015c0858daf0cca3aa40b59017031e06447858f6701e24b8a80bc4f306b615142fa4665830a4d442da85f08a6b064451843af8aee3dda170c4f320d10b5e1e28f6684df135c1d7411d85ae1b3c17040c59cda0314335857b1ee5031673680c51d5214d41d5811d1e16060413780570216008400d8ec901d2405a29acdaf02ee05d47bb8f67292612462da94a2875700a4248411d823a39b40628ea902e609bc02b810b0042006c0148daf075613c4045818502ae3ddc2bc84911d9203c407694751bd1124602480471eea4f847a543ab9cda09bc074817300ae042c07e8e37008615ec764426f818a3aa401584d307563dd43358f7309b63ddc0c285b3260e0d6a062ce6d00ae042c011801b005605240b580c51eea))) (q (ReplayFast.packedGroup 6 0x94e0918ea9018a09bc08b8e6d021609f414182891e963cec7b38363077500561298f7702463aa408b8e6d0aee094c7bb80151eea199413781231d52045c736810b0266205c45785d50c923de2129c01504a63dd2332c1231d52031404280890cce3dec26f86651eed199e0918ea904de045c73680c5021609f414182891e963cec7b3836304a63ddc2bb83bb877604d2129c1231d52031404280890cc900560918ea9018a02140448daf002a135c26a84d91eee3dcc7bd8667294216d49a8401582463aa408b8e6d018a094c7a5827b1ece09dc79d836304de047c77080572846203440988a5107a3de440584b3002a08ba405c0c50102008c29085231c6e202c0704253909a3d9c13781231d52045c736811f1dc2031412982831e76508c062825305063cec0918ea9022e39b44268f6706c60eee409883d2831094e4268f67077638dc06280810046202c07080df05c6148413781231d52045c736805702163dec33e84b9114e22b4407884b1132094c0988de9875a1a9a426c3bb1c6e008c06280811016037c17180e10a42015c14082891e763dec10c884c9017048c754815d02463aa408f8ee11ef212662fd8b188777048c754811f1dc2024c1dd81af093203b478581e11ef23dc429182ed1016034400a934a893306bc0918ea9023e3b84024826f022e39b401a80570fde201424c43bb8776048c754804904de045c7368035018a021404080570216202c00a84b3114e229440787e101da3c2c099857726ae3dda405c04904de048c75481171cda00d408f8ee1018a015c6f484b9096619f423d8f7b1ee60a0c1448f3b1ece202c87188132845202e0628081004603ac4054de982463aa408f8ee10126012413781171cda00d4062808100ae042c01188a7114a1f7c3f0847b01d63dcc405c4911bd109be0918ea9022e39b408f8ee1018a0214040808900ae008c034806102ee05d47bb8f6704f609bc14082891e963dd479d8f7b0cfa0864a50859702ba3de44e08e37039a024c29180cb101612e24e0c0e101be1484171884c8247048c06280890b2e02144e08f2da9423dda514c4c928aa1332093c12726192706a5581228d1f1cec9f940ad811e02b2091c1230d1e3c2a3c7c6ef1ff51a3e34786591ef91a3e06285d7810a28a2056c0eb01590f263778672875f0b0c36e435b8bf618fa0acc0850102082a091c1231dc20464736816d02160f248a9881b1032203c41681330ad615ec7b98f79018a022401584a90a3637a4078864b040d048e0b6810b032606c48a9881f1156048c71b815900ca0d6c29085311ef23dd4259800f25e90d6e0788de903f2052406280811b5e0d6a1b3c21904990d6e01180e301c207c4188830b05c34c8c05d4159821644cca4141238216143c7bc40c58216031408c81171dc23aa40918f0b036205b41ad8e3701da024c1d782e11eee0d9c0818de90bae454c96d9483103644ac0ac45d78316165ca50450f812603b40b681b125924b6c30c948285c30ebc0918f0b06b638dc06281171d52046477082e11eea03b40b681b1021600ac3278207290620b42cb88010992148495a42e182463c2c1ad8e3701da031408b8ea902da046477081b1008a015c085942509ae207c871940d00663dcc6f4810305c10ebe0918f0b06b638dc07680c5022e3aa40b681191dc206c402280570216138c27784e91eea3ddc7b99425281a207a1adc0c51b5e03f41708f7306ce3ddc1ad8de9075e206c442850f1eea11eca3784db0a1615d4249450f81fa008c01584e30a6251bc26593f50a2a1c4c88380b8875f031407e83671eee045c75481231e1605b408c8ee10362042ca55815086b703141b38f77022e3aa40918f0b02da046477081b101e20d6ca54820686cf008400d818b09de022a1adc2e11ee600e406281171d52048c785816d008a015c41888330fde50342698f7703160d6a170c0c5022e3aa40918f0b02da046477081b1004600ac27482e106b63ddc09c864f095212442858de9033f03c4048819f01590b86010801b031652020ffc4e50115056630280ac824703140c381171d52008400d82e1020e527c7bb808b1ee6134c27884e31ef63dd42d0847b0246226c092c575092d048e01488a50d1d031673681ff023e3b841d780c51ef604947bb84df06ce00d402b810b0056175c6f48091024613a40ac87eb1d9244ac256948c82b3008400d802b0092010c7ba8e370a6203f426481590115048e1d781ff024603147bd81251eee137c1b38e6d00ae042c010801b00563dcc2bc8ec90092010c4bb8f751c6e1644271853101fa1cec287808a8baf39b40ff83af018a3dec0928f7709be0d9c02b810b0046008400d8103096a3dcc2bc8ec90092010c7ba8e3709c614c4045815701c112d6081878e875f04947bb8e6d0aee0ebc7ba80e903fe03147bd81251eee137c1b38e6d0216008400d84b50116060c7b387872936175a25ac3af1eea07fc08f8ee1018a3dec0928f7709be0d9c7368023005213a47b9847b096a37a44e088a51e5a1a3e34784b69e5b04947bb83af1e57526c7ba44b581d203c407592f91e1638dc40681df01c22294290949b09650ebe07481ff096a05641d744b5805612d478580ed1c6e3a6e271889f8a62132225ac1ff01d206041d7c4e306b507fe0628f7b024a3ddc26f83671cda015c0858ea9008a) (q (ReplayFast.packedGroup 6 0x34ec3b98be0971f0d443b3869f0ad61c5ca6f94e70ad62e3aa73c315063a3f6c07d814129cb0d04142838e971f1d9ca70825b005a2e3c7f783c9010e0504a71c3cb071d2e3e5c786ef060d5386042827b02820e3aa6fc23f20460c54a6ec31d01f60d029d1c75507752f865f08cc31a6e34ec69983b30eaa1bec34e93a2a9b74e2435a4fff84723ffaa6cc2a5210e51eca6bc27929ab04241a054d38cf24f2c12154d1886a4992a67c2a5089a0fe2a66c43b0c6a1eeaa65c43b0c6a1ef2a64c097017d531e35a94c592062432a61c3ff14dd53061498349049652fe1cf82f110ba21d29bcc73b26f147b614e91ec82c3060c0b053878e260c549c38692a97b0a9482954bb822e0582a5cd3c302ca05fc1c654b78ef23f7c805908d0d7a43ea1d8c94d2002251c43983b108ea05b41d04b998e022e62a5ac6f70a3d50863b99420a96700fc03d803d00f20f2c1c454b1910e0e2aa57c02f00a251d2a56c02d091251d2a55c235044d150e2a28542a2031e9487f91008d8f13f43639232a95352549a154a7a5862542a52c6fd08120cb499354a3881229baa50c3a908523e4aa4fc4010f4a24d4805842f0ef243ec35e91d8a80724d435e9402a93718d40ca87bd0f761af435d87311fe1525e27384c8a92b009401481a6a7434e8438f5493804a0a74a04485590aa24fa8ecd1d921194e2e1a38403271552461d687730f153d1e2798f46a4931e8492451a58eca469297ac17325e9521e2af92189e6f136c79b4e6d837e39b2a39c16d28e5470e26a91c2828706240a152358eda48d282fc17320bd4c3e271930ea5c3139c970517d8f4245f29d9c7792765503e1fe940ea5c703ac9714d2d8dc234b25ccc6e117311ee61ff87b88a1f044428754838222520a145c76d051551263259486a6ab024ca24524580f24d52361c11724890f5636183d4a6ef1d9c9bb4c3b851230ea251c6ef09454c4627493108e5f1ae439744478c6a111a499c701126551de1a49476a8eb1c3ca3a52658dfa49922edc4df0bb54c160ba93049e77013479d542382ea508a057c0f3015d091e13e8246a84b05c4a12545b8cae516a96fc16d25bd523e0b98132a5d303ac9744cbb851232ea8b6c26922d908ae136822aa597181c965447f8cbe11fa9efc10127bd4e460c29390a24b139c892546b89e241da43cc41510f1518e0c7946281ef03dca3552ff83164bfa9f0c27d27c152363c19252923f1c1448f523f8dc248fa48ac16b1229244e3ba8912921709e448548ff8f3623fa47ec03d11f92a160fd8a84a8730254a1c5481830e4bea004c04300114fd607b93f48d3f1e0434f52058ece4812a3ec6f31fb9474627091d0a1df138c87750678436419a1c9c4e1072551ee38c80dd06394ece22093b320e951de148844107ad51d63c093cca8db0ff4194940ea8bf21dc80083a108f251560dc81bd1c854566205832922b24caa808c355202148c614f8717089e48c2a10c3b30f1544e63ab9138a83b441c28b82daa82305dca0e540f88564e3c48c522b8c6648aaa01d00b07ad496e20c925a9a8b04d46a253f38d5e1adc96a53e789e617d20d5c28503551a563898694a7bf09fc1648340a75309fc12153918b6a058a9b8c91b10e20e7a1c2c189028e0e141c143c9879212a29abc10301814d1e3b28676a68b13bc2f853218de63fca7a5c3fd1e95015602a85d48d2f1e1434b531f8112020c1a0531784d24d1a989c28524ee0f2a957c10f02ee4aba2edc17d0f0e176a986c10107814c2e07d91baa60f1b5436d8536a60b0d8c09b5303820e085297ac57b20bd4b8e28692e8a4af17ec92b52dd8caa17d2964c30b0db94b1e0d9940aa54f04d45938b0b0c222cba939c10722c9495e3258b26a3f3062c8e0c3830ece4a4a8bbc18b0be9455e07e80e2a27f0a1ca0840a3814a028c36e5133820e154228cc5130a321b72892c6850a5e132a248c1030921413e1b19418a02f42c412d501186a600ba807c135164d3fee084854a9eeb086c9814f7381fa15227a5c347123249cc1b54f3b8302449279bd3e709253cb63d091f89e570ffc9c84f0b86a60d548604d6185f603ec4a14d2d865a4794692d0990e412e66194871e970334945c88b810c562e62692cd2d1a4a18cc6b04d2d8c7218bc6964ee18f3e1c5c36e4ea9830e082a736c0ed100a10e40674e3790022064065800b029d0c6e04192dc86270c6c36a83129b5f1c04179489f8dda4ea243cd0530ec621363678ff290172514347c87d2451199e07c918e8ccb03fc1e0c097017104d609a86030c0e2c521ddc77b0b964702145c75312c109be0cd88251019094e0869402826b2ce43058b0c824705ac98540d18282424409f40c5a1c6015e46685d8802b03140448085002a165c79681231d52045c73680d10aee015a068c4d70cca3dd202bc0151e5609bc0918ea9022e39b402b810b01a204d471b80431d9104d601580c5011200542cb889e81a300ac0628089002a165c26481231d52133433d826f022e39b402b810b0a6238dc1298f7b01a20a047b381330f0e204c47586a681a3005401581231d523de41298f7b01da3c2c08f8ee1039a024c06280890b2e1324290826f022e39b4042810b1e760a2c13d8f6702ca0d8c0f081351ee2203440a880110f2034421883c085170314044802b002a165c0918ea9022e0484145868f1451) (ReplayFast.packedGroup 6 0x2d1c54c8a5f0dca1c04597828f1b6636c43e886c7160a4d74a42862f16453dc67b8846d1ed24d741e290530d9e1b5419e873b0f06505c1e5819103063dfc755859f164536161f187d11b0a45fc22782a507e941be5a58acb07660f1455984091ecd36161f1906f089e0cec3e187c10fa24ea41fb86cf29fe29f45a38a9916961c046c286b50d361a745a0876723aa1a4a6c2c44f1222243446f88571b0936be3b38daea9ff0f145598a7d169610241dc8f66a7530f3c1a883c52751537e55983b916954ebe5b283b917414ea619d8ab314fa2d1c5a583b908124ea2837c3f507e61b54771c7470f9d33be53e832d168d17e65ce832d16ad0f8e2fc871707c60fa41f287d1084a0d442b5869f24a61cec6778fdb25f64fdca6f838e99df0c541228b4716962d0456587550766326a2fcc3e307ca1f4419d917f1b6236cc7c0869f14fa2a645a58b2f168217e45a3828f0dca1c0467743e38fa22d1c3e8842506a249d48bf833b0cb20f8a6c2c7c10f863b8c5fd8c551b0a3394480875528420914125869b0d2635fa771d3af14fa2d2c56589010eaa50846d1c24504961a6c3498b4087c715ac3e883070fa210941a8927507f61e8453e8a9916962cbc3cc94ff14be3b8c1f187c315960ecc23988930dde41bc6d154ff88a23b8e7c085fb1dc549d622792749917322c85687d2a9fb49dc63754fb9ed615dc73554f1882e0a7c37a83f729cf1d047f954e590de248a9d4d3a91ecd5366a04809705bd4ea61948a848907120c36e539d82020302426c84d07ed45c6380871ea23f18245984c8b99163ffe44f87d29b5f1bbc3388fff0ce5368e42e86e50e020a3c4738daf1b4607046da50a9804e42a286ec4830951429e22694bc9cdf15ac78694811cdd41be27a86dc9917322c20a87d29917091c64584249f4719cc33b84e109021bbc2544eb78106021c1054e6f9cde3c342bb86571efd36063b885cb0f1935b634d939c99171bb43af83fb169232b453f832d08e6224443488df0ad6322c5a68acd28421a6c3398229259a2ad269cc32d169132b65ba8cad075233ca69ac051098a00ba677c69d298d336e08183c091db23b44864cc5862a0c4c38c918e99533f6c637c1050415317653f832d064231725c7cb8f08ca119c7874ba39f523adc2d18fa29723049c0d34b8f9ed611a478c4247971e091c44f4b7587720ecc6374b5d809a012c0fa4b59a91619c4245c4e71735091e12387d1082a105c5ac82a5084e15ac64586ed0ebe1e845ba94cf29b20eec5a68b4309162d7437d87051a71122e2458ca9068a33ba245cacd07660e6c64d43bb8e261b742458b91068201dc03780d5063a0eec12a90a697231aac13f867289171c4c36e9171062a4f641dd82550cf21d3c020848a96eb15ac64586ed0ebe0d0c1ab94d317222dd437c871316862d345aecb490ede197434e8acd284224ac49288e529f21ad45fe4b598fa22b3421885fe8d171b9414794c6890b36046b6862b1a69091e44f87d116ba0a9420b84150dda1d7c21387a10ad640b4a698b91048e1d1c1fc868b16b21c64389848506262e7e07e918e96b31b7418a831d014a120c80d90dc8d17405c1ddd3d90d1619ca123c75f0dda105420b84270fa22d74152902d1722534c2b58c8b048e1d341ac8b750e321c4c1c984850776159e82b87f90b890eee5ae871917020eea242c75f0dda2e4483b93a920dd0eee2428b590ca60eea242ccf308662e8a123c6ed0ebe0a9481694d300822e443d083f90e9e459c093848b090a15a40d386dd013a1c64389824706260e4c3298fdb0acd2d666778433173d0eee5ae87130e322d642198cdb19d60eec662502d86ae52541fc4b7580820a943d086dd090612a4888804f223d2d765ae8437086630aa5aecb5d08622dd25cdd3cb0d5a19c2123d3d9048e41ba5c8d4d3011213b45cd4b5996b22e4419685cb1f152e6e1218672971f2e3c3e990cd29e12e3e21387d3171e2e6ca7a94fb086210cc5ad4c9b8ede1bec34e8681237e1e2a5cdcb8f0fa6109c64d94e50eaa539c816869f17361bec34e86b51222237ca1094fb96e610dc61454f78dca0aeaa73cc5b086e2e72a72cc5f086e2e829c4c6b51a774e24a104c9b971e1f4c64d87550ad653948168717084e1a7c86992530e761dac69d94e1173733a42198b9aa9cb33b42198b9ca9c31bec34e94db18d940b65ab843317a534ee1f382a529be525469d8315063a539c07d811929c934ee12d808904fa538433b8cc380560f2264dccf108662e825c7cb8f08261f4c213869f29ea330c69d865d0df653dc3aa869d0ede31b4495892511e61a0464d94f907362b2a64dcc9b18aa40b467254f98f32155c48d4c6da8421e2c1dc8c6ca9ef317c2188cf0a9e353c456554f5853e1bc434f871724a61ceca76831529e7408c8588fef8ce63fbc33c54ed8de20b1c339867917c313b483b4b8f8fa61094213869f06a22e3c1fc94cf0daa45fc6618d3b067a53b43b5878317c253ac2188c5f274631325c7c4270d3e06841f48b8f22fe330c32e8d3b0df653b45f094f1185233c45e98ce5051e1a74372879909fa531aa78c43129df4ebc62a54ed8df6109ca4293990ed653ac2188bb518be1b943aa83b30d3a4e82a75c6fb19e22f4c66c87550d3a1b942e5871f29d34e243c44d3b98b610c46764cc398b210c46744be19986))))) (q (q (q (ReplayFast.packedGroup 6 0x28cc6098c2907fa489443f90fb07aa155c62a4a33a8da2aca1e8c7d127b60f445a546a390ba2394178871f0907091491b43d18f3e15ac1e8871708a61a7c902894f17c2120a1e8c7d10d460f445658b650eaa06bc1a483b30ee64e9451b8a3318b60a4c1eb887f201621cc46f888d073e0e843c6847308ea0994088816d0b961744193919922a54e961d9834916ca2a64985c29306524e3c1eb43d18fa20f44565485b8cba1dbca7c43d18fa22d1c3e88a990fa22d9435183d107660ca438081930eaa216c0fc84792616224242dcb65274a030c94e930b10b54ebe41f8016a74b1dcc1d981ef02920e8443b892f17414c2e46f8ba18ade50825cec35329552d96214842b18511a8e3e886a30fa21d545658a990ee623fc43f88df0f1615be34d894e8a2f1c3c3c0869286731f44096833916ca15bc28b8ba08adf1f445b2856f1a2236446558c0b085a0ff4196938b20162234a6f84728adf1f445b2841d26164f6c3cd842d068e0ff45ce938b24f215bc5e94b9d87721f4443f900b111a11cc1dc83c51b7a33bc3b98bd3065a33b25b2c7d116960abc3e893a516f62e749d78b65068e0ff45b98429244a21fc1eb83d50aae2e5a912c42907fa3ccc239833128da0d1c3aa941c87ab10a41fe8f3308e60cc4a7d877328da0d1c3cd87550d820f5439c922510e2249443693c8a9f751b41fe83470eaa10a4799922908e621fc198941d90d221cc46f913927930dac097868ea74b1f4498593db085a2d1c9d292790ade2b2a9d2c3b928da0ff41a38755055e21fc805886910e6237c446913906d611cc09783310d1e2b2a985c7d1156523763cd88d711ba247488486c107bd15be1fe8347077210b43aa87731e6611d40d883a110e221dc43e8867125e43ec1b5878d0ade0f52799c77307fa0d1c1dc879b1122223c677887d0d8243ea677c75527491a3e3b994210b2a453a19cc7d1025a0ce467745f99a56357c9d18d7e8a2f2dec2fc8b7286731f445a587d114be04b43e883391e664f6c216875505361c5c3cf94fb28aa4c2c902894f0482441c34d851728424f2449283fb0d1d4c2e3e88aca9e671f447998a5ea4a34e3c87d4f339e6649dc3e893db24a211549fb94550d463baa799c7d114be49dc3e8930b18de494422a93f70d465072750c781285138b67998e2d03a63a82a55c29d29551b6e36686db05bd507678b8e3f03823e72241c29b283a120a19cc7d1025a0ce4677d3db19de2d2a4e9c32d13a533be5658cef1e5629f219cc33905361c5c3cf94fb283b1bdc14d920504825072a7dc56b09071bc4902848324bd53d61968f2a8bf317e47958b56a9df0cb423b545f854609541134f71807e00ec08e4339825a1f44a7787d1168e1f4492893db14be0ca414987d10ad651541838b2f0fa20ce47b85455832a2cba9edc7d115c14ea61228692a6bb0ffc53e4e39838238e292fd205129e13b42545251a4a22dec2158b5aa4a310b421b8c32a4671d9c928506f90d2237c1b585770f193d4e6df93709d7b1dcc92f4e7183823c5a737d2a9206d322e06386331c8502f608080bc87c73c4476881c91d250ce6919906f215e2162123c285067104b61238c8b0fa204b41f1844f1cdd38967128e9703a63c826d9c46f1b650f8e1f18e090fa204b4737cb4706522a62096c3e3025a113c704d4f5219937e62368db39b663af40e08e089b6706f40dc8e46852b0a5478d8e9503a6388a4ccc245229d0a56a2a8eb90382381a0feced31e36072474a412d9ea60f8c2b5950907ca04b40fe931324ee4bec14a41fd8fa207f4351cb4b08ff0ecc56541fd86ba0f9422882af0fa215ac23f929f288640dc40881fd14be3a9c08f935c83fb510c3518e7103fa37e2408c18925f51a8e1f283cf02e6297c737810b002a04c4408841088ff15ac23f8f090cae5204a7d447f8ad611fc73593fd1b66297a23fc12b052b09041c4412d9ea6542422887c30f820f8c3e8856b29be4f6c9d4930b025a541c23c412da9be0f140968e771bf607f60e08a5e825b537c1e2803502e626645a38b4b15322acc52f8acb2a061d543b98701025a07f41a2885b28be24bc636878d0d36540435186a10ade15e484186910d261f8427a84ab048a418423f82f1042e0a543ee53a98ad64f6c3e894df078a4ea4a6f83c514be39bc08f8db2aa133d4c3e187c107c61f4414f95052a120fdc2b5899b132e420c8888306aa13537c1fd84732a0f2244a81c8df10e62d2c5598acb0eaa1dcc8a79491048a48dca815505853e0d4420983f6a7533c2432b94fa9ea70f8ca7f87d127520f14a6f869f203a3d4ca81ca991596092c5a05501968e2d2c34e8b40a9ff104c8fa53a9878a537c7b4535da3664a7c8dd8ea69cdf39bc8d9815f1eda01fc0e091bb1c6939be6d98e6f253e510a837c5570c6613f43004f938dfe1c82753cf111d26074c7104e6f9d4e06f40e08e049b47092c64d4d858d3a1c7a363cc0b07662f4a1f1c7d119de36141f187d10d8e1f043e1844f08a20cec53e8b4715322d2c565906f0766368c44984790f4239ba6d1c70110ba23944808da30d6939be19d8b2f0c122bcc52f8e6f034e027475386331ee314ec5824ea79eda38ec8d981b91d5939be3b381269b673db40de8ea68d8f0f8c3e886c7297a0f1453e8b4b15962acc1d984091f251b1e6c283e30fa20cec7378f7114fa) (ReplayFast.packedGroup 6 0x41be96684730452413618f82da9fff09549c34ff587f20fd41a884249e5b10c45424e098d36123c3384d17854a11341fa468f86a2533a08ac1150f461a3c3e94bbb8c162cc2347c1150d1e2eec68b84292129345e68b8b449b2343fc8f24d178c162b1c2e9c4010eb2345c2e986b7284d345e200875907661dcc1a490fb0ba621fca1388df0d6615b43c648e78e1a239a5ddc1151a2e2eea424c8491065345e08a868f0c8e1d6420086e10f4a24ec43988df126a402c49f90011a2e182c5604d85809e014434c4d81849a212440f4d5b86521c041ed929d036611da69dc6fb1b09345e1d98773069210a45b2875d08ea11cc1d0833129053436114822699570efc0cf45d3927e400449a900b1276237c43983b30ee60d245b290fb0eba11d43c683a10532174c0d892da994b2fe41908c5098db1dcc636468f8d1e313c08a4c6d868a33ba627c60b16551a3e08a868f1775304e3b38f2c9777182c59649e988662ed2347cc130d1e0ecc56046818df61a743b786808d1f304c08a89e915ae1a3c5604bb5a3ca43245da4a3fa3724caa347c6e10eb21a3c51f842708621a7c6368bbb1276237c3ae8c4f291a356a51fc6e10eb228fc5dd893f20022ed45394bbba84e47945dd4c6d8dc21bec34e8c07271224943f1942717770fec6524a3f85c6368c63691590d362eec49f9001176a28fa5ddd1e5147f2fdc5dd870f0f021a4c377876723a91a3e3ac868f084e10c469d869f1c12313a347c2af0ee61d6451f8d17127624fc434887311be40043ae94210f1a1a6c2e98d0d08e60cc43478cab219a494c20987831919345e3708d169a771b8460389250fc6345e6869426947f1b8417183290e02368c636869b1a4a0a7c37b942707f62ca438787810d26424c7ba904d0db64dec16c49e9822a27a451f4c338de219d251fc615157127a64f48a3f02291a3e1a2868f06d128fe30a8ace93d3304c08a89e918650d2e1d083a30696011c51f824e994b43345314c338eb21854652893b127e237c8008c071a2e2ed453549e9982630cc08a86e113d1345e213869f1a2d34361fd90cd03f532ae4a78c1093d31dcc3ac861519560fec20987a5154224ec1a289e8995743345434c33822a30cc37087590c2a2f6c652d1e514d530ce619811498f744c41034c6d9a762e62619c615086245643ac870106521b84619892b18b723943904c33974231ea609c60b022930263778670980f1a743b7878a97e71bbc33a4bdb927a2f4e4728bc186521c043904bb5881a4e32096c4270d3d045608a812d16992dd64258016825b04540968b4887b710ac14983da96cb10a491449e98eaa41ba480c02d093a534a1eac75507a9216ea7486b48ebb1d546c047338eaa216a363c6ff0e3911f61fe9138883b077410543d58ee23fd21dec127035904b608a812d159904be1ff938f271504b60978115025a0ce6a7a8a7e85e73f6c9fb412f822a2b34097811516ea04b415782f307f62ad4912887f21f60f542ab8b3085e704547ff424987fa2ad2097c1151dae1f4a096c12d15c6045609687d1067204bc08a841d049234446c88cab07fa0f14a6f8cf128da52842298c5e84930ef43aa841d078a537c23e82490e2e114c34f87cf0ed61e0c1798ca519d20ff4a504249867645fc1248f6728da2f0223ec41d17b631e465c8409065a1dcc7b394e1067634341e8c4530d3d045608a8d9118160cb468882910dca0ffc678842922a222048058853111a0ae42398229074e0f4462f871708a61f3c210937887a32174480824b1b1e1c3c3c08482822b04541decd0f19da30243aa83b30ee63cac8a8917f10fe1c5c22988df0f9e1e343c185cb1ae104563aa856b0eba045438b84530d3e1f3c3b5878305e6301c196847c85e70bcc5e9832d29d50bce34e86fb0cba1e6c3aa8349271250845f99295124904563aa856b22fe2d9412482930e02045423e870f0f021b1c5e989e913ca0ffc2418881112624ac1eb847308ee1ccc1a683bd077e0f4449986b50f12094448685d10fea215c3f080ed05e5120e380885d11ca240424186b48d8f0d241d9935d261511f66038f2b19d109266148f2b176904563b7869d0df619743cd87550526304c1d983bd077e1b1c4f489e507fe1b94a6389330d6a0924488890f121a245c83d88df10fa214442b90010cfe1e2490083d705760bcc23b847d0ba2024c08a80f12025304e3b7869d0df6368c3c594db17a51d765ed8cb90eba114c34f8d0d17c31bec34e93888ebb32e41d98c330e02368c686870f0f024e241e8c69b0d261a447ba87671f4504be19c87d1025a0f44570812f1b2232ac1fe83470eba1e6c1e294df19e251b42148c5f0e2e0a6c229869f0f9e36fc6c7876b0f0635cc2aa923d26e222442fcc24521fa11ca097c12d0fa20ce41e88ae10c8e17e465383fd068e0ee43aa879b035e0f1467684290ee63ccc239831f025e316c38b829b08a60c543e78dbf048a1e0c9b885551ae104be1dc83fd1e6610a423a847301ea1dcc1a3875512323d2c43f812f10d221cc46f820722720e84a10878d24f620ca519c2f120fa1a022fcc12d0fa20ce41e88ae1055e537c89b8a330e2e0a6c229869f0f9e1dac3c185f9194a33a46b583fd244a155451bc87f07aa43ea2fcc7550cba1a7464d8c6d048a2494a3d94f90bf128ce3e8812d06720f44a6f8ae1055e)) (q (ReplayFast.packedGroup 6 0x106459594f5180e2fac9318bf697f31d541fd84410ee60d241d994b72a164b54997872f1246155c2aa887328420e7c34d82451872304420c8bf9175a2fac603956d17ed30466088c97191a301cab68c9498730ecc22083490ee64cbc439839f048a4b54a7a829127661c0c3848d311a4255b461c557b8b9e04d2abcc3cf083555de26385c4aaeb254484687091a6d31fe4a8908d0e1231faab9c773293f0d24220949eaae30a6c18b556faad6064432d556d8f0a1c4c349556ba68a196a9b7c28d063e4dbaa95c7852a5555a6220938b1565559e3058ad6aa8345e48559541005d4df614f937caacb1e142df5269875a49a2ab1d3f323b1558638c9254a73f1c4c9cf4c6d8f0a31b280cc3fb2031059e0908166a7531c3c3c093a8aabf056c2fa52f38daa1e845c88783024e4bcaaaec28520a9477637e87091a5d1cce3998925180d31b6338948b23b91cbe1d6844106921db43cd932f0e5e31b2aadc24b10fe21cc1cf51df89ee1c748ef8524aab3020406a91aa9fff4d440b342a385463ffaaabc31304fa46aaaa3c2932a8d5556811831487bf17ec1ef555384fa0972aa8c24b0d01553e34e867ea1b71db486d454d8a9a456aaa6c6fd22b5552e05181acaa93025ca4e52d5888a1c2c14992d4aa8f1c3427b890291cf13f4473554581ba07d2aa1d3f503e5550669a849d893a12329d3cfdf20164e9a2d2c7db0f910f563b885cb0aaa230446f85a523be0f526acc4071ab154fe9128a90aa7b2b64a9dc401167154e67dd8fbf0f0e3e62a9bc7830e9d54d61dc876d2a2954ce1bb874eaa6321f439a83c6aa5f1f6c3e55241851e0c849204cdd8e163372097c3b9025d54b68648a36a97705fca5d552b874205242df5529886a2b0aa93c4c70f0a1c449e65525886a10e4610551f8872546aa7dd51f14e904d6a7d81349dc73b8c1fc51d591224752482c65d0e0e092c482500f8fb21eba63ac7630f5d315e06e8312826b04d45754bff93022ffc1908c5697ab403c63a840b1a152ebe5d78bd4826b300409a95238fb244f2a89d5131671548646f8c06aa3f103459c551d8de646baa85c7972a15527e9f9949e8a0b155428294eb8f3621f4a75551b8e164232a8cc6fd0dc24762a8ac409124133be217876d0f2e0ee41a383fd0e5e33bc997c87f265d542e3978739123a4424997c947274d1cbe360872ea21f443c30050d583ea07c404e80e2a01f10041fe8ca099bb1ba420691d8980315ac9534bf589d617d22b2c5bf0b7a15942654baf88020ffc6004a818f3e1c5c86a4505924a1d721ddc083265d04d609a83bb166a2c9ca8a85570f321d5428285cb19b90eee09a8b35175e2c9a09ad00f0f6a0eec2b58bf52a1604d43798a8115b1542e6bb8d030de62a025facb3517ea15aca85813497eb2cd48078bf51aed545e1dc9158aa2b15ac09a551388162aaa807c56b0f46403aa88cfbd1c92074c75f50fda1fa0fe2a83c3e90db92e4e09a8b92a9d71cd448d4f33885a0f5a5c8c783067928de20691d4912b13f40ca842d0c663fc21ddc1150c1e2e4444a85cf0fb61bcc3aa8a370c061d7c79983bb15813e5620d8f9487772cac539885b16521c3c554832d077225f44bf879f29ea493c56b892f089e0a9480086dd271e444452a83bb24e93cce5958a7310b62ca43c0870f2a222a3a51bc7db055e180c5548b2b12fe25f4a758a8f239a2b5c56083fd077228dc79993870aaa2954a0e8b18a9d748948568ad6a39b1e7c38b9255082e473244ac115164e045459a8b91022a22545d7cbaf14ea45eea7a8ac2975f0abc2ab9506912b2e443078115112926061968329175d22563aa87db0f32155ca7585cb0a0b2b6458d878315560ee44c189810de61e7c1e28ac30ee60d148568a75065a10243af88950e2e113c152941d0dba40b4282489594ea2a4419d91d51b562252282c505222245eaa75ccdd0fb5473688894aa99bb155c3cc87550ad62b648568a75065a216c5998aab07720f14a758dc11b5647347ed85f4972304543078cdd0c062cac30187db2a262e42a87c3b30852543c9275513958253d476b8a729723180c2e787db0de61d543ed8ad7082a0d44a558b9103f629cc42d8b290e1e1e04a88cac1249e10c4241892aaa1f24bc800847496a32d445e4550d9496540e2299428a71b10549c64cdd822a5434a814bf599ba53d476b8bf4aa1b2cd4a8587daa3fb47f45b243bd81460ef2a85cac329ea3b5c53a5503822a540a8facd3527992e463b1879f23ea54143e087c308a2028c5c855038fb653a456c460f822a540c301860f15d154268b2818f010617d2a83d2a5158628dc5555503a9f62baaa80c41723f553ee3048b26a9d72b0ca6d8aaaa3fb47f492754e9882a227aa70c3ff14e9503e190940e96a32d44a0e8ba4a9b7493c9c98922a957113c3df53938ee64e4aa50c79b06921dcc95d924e8d231c3c34852558dea49528b8c32922e1448e3ef816b224550763c1937a90b71bec34e876f10b54f263768678a44b0ee4a364a3787fa489451b53a5808200fc33c538f840210cc23c538d889e52f29c4c7830b754e1e100843308e94dee38b84530f9d493e3b9924ea42b1e1c23951d58862485289cc40b15694056200879508520d243bf86b3202a1e9289bd00b0e69031626f80c4a1fb0a7c21247358d821cd41eb50958fba1fda83ec1951661) (q (ReplayFast.packedGroup 6 0x2aba0cbc1351a99044e38c8112800b00140cb86470f6a1f541fd859908820f3c5ab89d507f611041a48773032e4cbc439859925aa00140d78205144a186c8868945129a21f48009075051a0ecc54c839f08e61c6406e8245251d081600289d507f611041a48773032e4cbc46f88c110e616649f992d522d226ac8868709129225144a688e510fa400491483b307620e841cf847308ea01140888265040a2cbc4ca8a991752454c410881f10c6438c19986a10e392ea612285cd25821e44255867d0d361a545a04b5788b22d5a5adc3b31f3d2d5e8b191e093570fec2cc80051609235638c92588bf308645d44197800a0fec2cc81971671080e26f87ee832f0fec22083490ee64cbc439859925aa00143da83cf135627540cb8459165e080c5ab8b5b076652dc38c829b073e22342fc420391aa3fdca4d419793aa080c4d583fb0b3200140d78a25032e11044a8910d217a2d4e3168d710abe17749dd8d8c944b0fec22083490ee64cbc439859925aa001462a8bfb076652dc38c80dd05360e7c4468245251e11ca4eac005079e0abc21049ab87f611041a48773265e21cc2cc8203000a26ac4ea894510fa48a4a2a819787f6251443e9075052e1104914894d20020d243b9932f11be41ec439859925aa001459783b30762065c1d0839f08e611d407a886093ab11043b98349211a443485e87091a460ecc699855f0bba54aa4d5c3fb08820d243b9932f10e616641018005052251dc9d991090e061c244a68d33221a348c2af85dd0f0a16fc0a4895b87660e82489c6bb0c0117462df87850725080e002820307f62c542ccc7730ea6527a002c7b50ba2001432387d9122610644ea93d70b31244e3da80050c8e1f641fd844106921dcc9978873079e0f144d593d7076652dc1cf8f9f111a091422b8473063e244c38c92c5062e0a6c20d49138c8e151a002c5d107f6001420c891314ea11041d994b7111a11cc18f847506921dcc9978873073e09141d087b5079e256c0d781b1037a11640d48ef692b71dcc1a492d5148629e42ff80dd0dfa1c6418b828d2765244e22083b307f652dc446847308ea03d41a48773265e21cc1d0816d073e001420c85d111be41ec96a8913128a21f49149075022206c414b8860923f1a7448f491392a242343848bde800b1744002875707f611041a48773265e237c83d887325aa080c51283b3296e0e841cf888d08e611d40b680f512b61af414b908d128a21f4489922892b741d49d991090dfa1c0c4a6895b221928962e880050eae0fec22083490ee64cbc46f907b10e64b5463f8945129a21f4800922920ea0a5c1d983b108e611d41d0839f01ea244e0d8811110c3081c132882d106620643fa8861049e0ccc34e8913284a1e424eac5d1040626ac20c8a6e935700143ab820315491746002875707f61dcc1a492d50f3a080c14894772766442437e87030e12253488685d1167a1884314861b1a4e352464b8d5d18a2289451089d5172917461fd947722122534886900b111a0a449d987030dfa1be400287570ea211041a48773265e21cc96a8203079e17444ad8b1107663cac23a83a1073e0c7c0fc81bd029209144d5862d166a2cf43978b1e939b08645a9822e935735d46288b950dda0374838831703de0a9ca2881ad0276194c2c7495b990e328c64f8c970c5a3244397c55f0e5d17461fd947722122534886829127661c2438186fd08820d243b9932f10e6080c68e91dd1a620ecc1d081491a4e18b4690855f0bba55922ccca730c0a29aa089c0dd062d00161fd844106921dcc99788df10d2542c2a985d10ec200141d6836b0f1a04ac2e3858e800b0fec3b984410692542c99788df10e64b541018599076652dc927942107420e7c44684df04d20114089859b02e211cc23a80f5139a1064002938702a2256c8cc40058baa1fc4467800517c626aa4e6c44106920ecc1fd94b7111a11cc23a80f50ee64cbc439839f11be493c1d081712a16166c022942104d2137c96a82030c9e17543f888cf000a27345f1c84b180e093a397c5dd277516661fd94772212402c4a6888d221a0fec22083490ee64cbc46f872f221a0fec3b984410692542c99788df10e6080c1d9924f284211d41d084df0b3205b40de81132285275684884c701ba3c2c806472f8766493c32684748ba30fec22083490ee64cbc46f887310d21ed41e7872f06ba0eb4a48836b06d217441e2878d07420e7c13482190c8e17344ea87d91f3e11640d7891510422ea641f822c8e5f0fec3b984410692542c99788df10e64b54101872f083227545f38ba90766493ca1083a1073e301c34d859b048a2f94ab68be293ab0fec3b984410692542c2a9932f11be080c14894772766442437e87030e1225346a78d1d221a493c2cc85c7277634fa397c773181e321c1d9924f28420e841cf8c070d36166c1228c852ada320a2e8c3fb0ee611041a4950b265e237c439886904060eb4a48836b0f1a0e8408684df0b365042101c3fb08821dcc1a483cf0eaa2fdc1d994b7265e1cbc446892310e611d4239924f28420e840b680f50ba21a6c21083490ee611049978873074201141cf826525aa55cc15789d50fc2080c3fa86fd180e4ecc14b824e93ab253c4ea4bf78eaa0fec220877306922fe41d994b72a164b54997872f1246155c2aa887328420e7c34d82451822) (ReplayFast.packedGroup 6 0x10d45ad525b8e1218c43db525588a21f2a84fc69d213d49163b692c321b5480e49e91ff91ca2e628fec7b50229478656b83df1581476e27284cca3330ca44d54fe188763f8493751698eca129c9e58542a28b13c4a0a51439cae06e4766513987721d5c3c5511f865a26aa886d3830f1144263b687b6a1731d9433950758ef24ec282bc7d12289412e1fd947ca05b4a6c8ad4011903a211c0084fed811e03226e3cf8d1ce615e47c24d6d8eae21a446f92cd1ada2ea26c3c417094932be0c3903e97770d641fc486f88d23e7a2b6cab510de32bc1fd8755078a2eec34d856d259a21b611490888adb0d143aa83b30ee62194436892f249e303c09a81151b8e37142b687f297771d54a10892507660d143b98bbb1b8a412a5ddc1150fb121be4378bbb1b0d32be7f6902d078a0ecc7cc8caf08162d3a657cfed227232ba816c1150fa93fb688f902d026a3fb457a504ba9f22cc2816c60316613fb608a909a981b008c03f813e97430a948ff47398f1e129c9ba45958256164a19cc60515e909261d98005079e2e841e282490672107c3e98f9886730ce40028ba10b2a1d5c55a45959fda1bd41578761000a2e84124842906922ad45a492250b2a1ce4598459587661dcc43f900b10d221cc46f888d06d20dac1cf942108ea11cc0b983310b291ce61d9842906921e6c3b98b650e6a17f439c4ba1a05a2e8482587531819412e0028a7f1b222d3a5d0d02d000a2d3c3a98d8d124a2e82816ced70671000e5f280030fe10ce6002833916913fb600283df162d3e8e8e886949c131a6c5d44d8d880236326c8cd9122a1377634d87909bb7156480a4d93a1124f6434947398eae1ce448d886d124a376a606c0051b2653d46064ddb86d235b43c54dd98ea6493c4928d8d90fa1f8c87d8d898d6e1e924e6c2631399240637789009aff0aa48164d5f88024d726a6c0ef26a9352e03892449a931e0c3e54d378f3a495265dc04b197534ce3d0904a938309a44e04d3181021542695c3492ab64572691c261049d152627785488d231e043484d1d9bb2246a651c6b126c5327e3e3903d0f9531560438c54993b3dd47d14c978442097a64ac6ed2749324603f8548991b020c9014c8581ba403262ac07f0a952ff637091ce97f71bec38e4beb81262fea5a9c79f0f061d3c2e290570ec70614399d35102bd1b0644c80168ba704349724505800a2cc21efc76307be04d4301850508022cba2e7c29307ad0f7e39985cf076610a400281150d821d8c1ef85d317d6360a399c401000a0454360876307be0ecc1a48b5317d61ccc8f38b4097d734ac3aa91e71afe368c9d18c552316357a399c7550e652d4e2008763168d26ae3718f928d831d8c00289ab0d82361a4d5c763000a21be3058b4e8ec726ac09a85050df30fec44f45cf800a180c09a81150aae10a41d987550ee60d2437c43df8eaa15ac3b983490f361d8c1ef81350fb6173c60786030a0a2494200886f229217ac6ed891b0aaa357a437c3df026a14143b180050f5b10045a743df87be1d8c21485d3000a04543aa856b1b0e45248f38d5f1afe352c2e5865d29411b0621485d287bf182c00281150ec610a43aa877306921eb48a491e710de249443e94f90d820f7c6ee486f87661d543ae94211ae21a746b547ad8c1600145a7876387661d54002877306921e6c4d581350b9e303c492892310fa4544301850507f60ff4437856b16a645242f58fad1bb60f143f987630aaa1eb437a8bea96a72ff41998c9c90df26ac1a48773000a0ecc2148135181e2494495887d22a2180c491886f07420524497900110ba1e743078a7316564d34547870111fe0ca494e8193271e11e40618a5503f207ba282c60306921dcc21483b3181e248c43783a1125e4004492887d0b9e1d5428293872a1e47f41eb816d05324b6a282c7550a0926ae002811522791be6a75888f124a11d492781f90d73171c32d43d38f0a55da1d8d4e5073d001600283d316a61d5422087730762423438486f90d7242f48868951076634dc22083490f36360c6c685570c5a4dc44d58d7098a3137c3f84b5387a60ec4220895118a235545a98d8298ff21cc9974c5187a60ec4220910d12a2360c30d8d8890c317dc48e43b187620016002889e8ed30ff4552459987fa0da2252c6f51fb90ec61d883d3880216621d8c94510fa454453e83d30762251c46f894f0d3650843aa8b1487a7251443e915114fa2cbc1a487730882251c43983b3074205241d8894511be00144a78ffd10c21a6ca10879115e61cac39485c709f21294591859f17c60f4c5a386e31fd912964cd9205094a1bc412087690abe31449bc85be98a34a7ca0b9055290d21864a69001128a21f4220907526de11ca1d8c94d2002251443e894711be21cc4a488f3000a11043da877306920f14ab483b307420e7c61c92d520ea48a47cc8473076211d414b81110faa06c407a864710c130e61fe8ab297c721f48578be298231d944f84c0f8eaa173c9274bfb838a4b6a5fcc6e30e412fde3b29187094e1a6c8ed858a97cb05c48a143a5808e01141d248638e3a382428844a18ed2162c2c784a110c52f8e92e860096a711043b9910d217a2d4caba4bdf8da6147a5d4c75729212d5e46f932e944b1e74ab049d589d6164a4d5c245217126569d7822c90c704f404543338dea496a102ca790806)))) (q (q (ReplayFast.packedGroup 6 0x284403c801b00f617e4213845313b60f2c0af899f07660d2450587d1142a283c20087531b1a1b84438888f2922473a505c99f00f201dc5058213040207f22fcc9ed13b6284403c803d007e01ec3b983b3069210a41e58f3f1cea3bac64a8a15080237643a98d8d02ee364443892f9073e205413185f892eb25d44f58717089e0a9403c807700f601f48c490cd0d3e407c18a928f00ee01ec20b83408ae7248c2b987f293bb27744e583ad144d28664f389d7075a28ea4f5ca1913d628f4b0b856c93eb27ac50c8a3d07be27d2973c08f01d64b9c7f65617947a27aca71824906a227d2b0ac03d008217742c64c958ebe3252b08c0fd2c21584e0d08359299d584627185310a95506e07e84e30a62506c26552fd8066010c97e422b8456508e9769422ac1f072ca0550398102021481c80b8ac1b41cc8f384ce99870214044814702821d9c661560b8afe161c3a75609ab362c32b01d60315a5581e57096058c0e2b5ab01c60315ad58069318adaa9cb53943b28ad2a9cb539456c875f0c222b82a72cadf29ca1d7cb008ae0aacf559c56956018ece1e8c20f8a9f08162b7c3da83b90fa60f147cc54e58ece2a7c1dc8ae30ea21cec56e875f0eca2b84569932b1276237c60394e515b557fe2c58306841b061c1064de984320194031884b107e22641288de9283157f603080652bfa05426c0cd81029d57f640f88ab096557ee08781b320bd51ce0dc9472a887136487140fb81f6510aafcc7eb22565222764c10f1d91439e14490e6abef2d04587860b16514b1e0d895f098f706cc63d92c6abeb2afc0028ad4abe70e5c12955f182222f92af7c28920a957b62988392abd725bc4c9800512d557a61cc82528ba705ac2e955e783c246ca404c84b101157962fd85a325b5578e3068afaabc319548b252738caa49ca936c18124d94b9e97380aaabbf2a240cd55dd809a01442e051c78316471aaedd2cb1672181457955d9965e184c57455d78c9605b410355d5830e4c0a2ecc5d52af61762ae9c9250f11510e1819442aba313bc2fa441d81fe063420e55cf88822b6aae6c2cb0675572e13383990499572621a8c14ab8f1c7c84c957eab8b10a456655c384f2096aae0c0f91d5156fe1f2841ea0fb41f453054c18efa1c1c21e94c0ab7b2d34addcacd04922b8aadcc081267d56de0c883cb011217d2adac37f078946e68dc878aab6709f412c55b1914a12caad7c2db084156b60c0820aab5727242df55a9868e10141b455a78df64edaad2c2790681568e07f865722c95686646959f89de153a850c55f214156765a18b4d0d3a2d2288ec4ef2239566e09a8b36ab331ba4a1350fda1fa0fcaacbc321065a26f2acad57b0f19564e2af85eeab0b1c542808536a6eb4f5c2fa51098e1244229b4c70f0f023612230d5851909117e3a986e10dfa1db49ba936908be11849d05369a6ea1d4c37086fd0eda2544a53894908d64da29bac6e10ea64dd4a13532986524ca45e053558dd24d52a34c03f28d1564627289e30b6600ac2645103851e440aac7c779086a453aa49c6f1046e524a686c2451a19467636185be8acf1d1c2b3507fa33a032a83cc59d0b423b3282cc17125b523d623784691f6521de27190590a9614ac36e47e7873209420ffc05103fd1a0e386834908521dfc125868311de23d443e87e710ee457483f9078a7171bd47f942f5885e4e2a177c2f50d7a0bba8a6c707229921ee385887aab1b0f147cf558b882a52f2ac4c1b31c95561e434932eab0b138c26655838e5a1e92341c77b0d05440637491009a571df46954a058f0a131c38883d30e9e1a649a88a04a98f142406c8536a5cb1b94a6351378f361e9449e8935226e4b92ac0c37b0b254b4e217887b90f6560439692d2ab034234393887aa4cb1104932557f8dc21e92243c6990d26121ca4b514d887a4574125914d05e155f63b38f7504ae09ec1c5521186ae0aa41fc488784f6221a1c6c76707220e341409210aaef3afc0dc8e48aaeb0a3c1908904aae7127c2c9515b8fb24f5a489cfdf11a61564316891322b555a62588fa48d071c14341521f8f52487c38f55658dea558e3ec87b0aac310c48ac519f882654141a89233233e3ff440854038e6e1cc4395840127e710bc9f9956328061e923d6c7ad15c5556e3b3803f007a0e3aa71c76700f600fc01e807929c50e163b3838b070a0e4264ec7810e1e32743485329a65211da64ecc9d0d25551e4a78a68aa5b43fc2e7552b822a479a5cbc603172d40a614f84132051543e7228ebb03723c72a7cc3df158d33b667683df1a1d539638793aea94310046ec4b6596ca5246216877306920ecca48549b8fb602caa48c95b28ef06c423a54158ab2065430050e987fe45448a59386a193479486490e8a7f71e6caa353bb843a0ab2333c1db0ccd46e68dc9426a76322fc491924ea75f04543e351d9880210bc8ec53a5886a4feca1053758dfa1db449e893b126a239446f8fdf0e3e1e2c2328950a6e310ec21a8a4896df10ec21a8b6e970b00145654b83970a181c5c1536f886a23a242fcb130c062cb23dec85f0f794d76613844118614d5614783c6a5cb0a4c47352c58e7e1cec2e250cb8c62432a2d5d1d30b554b0e37e87bca2030a442039100a53b130c9e6529b8ef2527a947c1150fb54976a9691e487b710041ed90ff284d457e8af880c96b7) (q (ReplayFast.packedGroup 6 0x43048bc815d0b8921be31b863d170d1c7e07894888aff062c2bf91c08db71bfc47288bb23bd1a9646f88730ee60eb45d4839f0d364ea21e6c09d12710f0e0838ea885eb158c0d342a785220ffc7994213804e00ac0d640db80fa3ca42328f1c80fb11c4437407b81fa4c7203cc1e7236901de3b38355072101060b88150807f0a9c06d80a6807700640269146806316cc4f1802b099900760c285b313c656442988165023e07ca00dd15d21fe3faa00cc0190082481400d8019192a30e200dcdd90033325400e80190d36006c36d89fe8037006c00e82f5006226d438f89fa8063006434d86da8033006c03b807b067e007417a8c95006201e401f801913f601f44d69597079a2d143c783b90426283a00cc019003601dc03d833f003a0bd464a803100f200fc194803b13fe1e3c1e68a3b142a0ee4109d28f1edd01f600d807700f60cfc64a887b134d00ee901932a8033006c00e801905ea32544e189bd136e26d43ad86ff276e268c43d841f0075007603b807d0032142c2a54019803200c451c8c951482006c4e282f5265624f44728b990d3600fc020934713d5006600d8019003a26fa00cc95f0031007617a87571316006464a801b003a01ec19483b913864cac49d88df180e26ec12b89b31c12145a01ec1bf03a23a4a00cc2f5192a006c03c807700f60cfc35289c3146a00641e189e7075210c47b4845128da27ca00ccc950d4a28d400d89c300ee01ec19f82f500f200f400c803f01be268421b82130a760f3451d89ff07721b8c7b68f391cd638d41b281c12651084e64a801b1342006403b80df00f60cfc17a8079007a00fc5168213040239947108f111e02074c1b18e93120e3c22352c2f508161d6c3ca801b00ee01ec19f852100f200741e689a5168a26f41dc8dab04ae277c5108f490862092c23986a51122156475e49a585ea102c3ad801b265624ec49f88df200226944df83b9180e11cc4dd84271d41269617a871fa65624f447286e117810bd664a801b007e01044eb89b1139e1b843808329138e10c44e8871f13c21dcc5da93a105ea26924d3c41f1ee1265e21387c8856f3df46f682b71e7926462148d2a92fb1eac37a841a92cf0a4c8a6495f8652262a018cc95006123461a392d4806300c44cb46db807e01045f9403b8dee00ec01f80410db6147a018c01b12be259c018832900621b8437e90c318b6252243dc01b00ee00ec01f807b0dee0a7c19f82da8f7f11143df45f98fc655fa018c0310bf11efe149887a8bf317e401f8a0f0f1e27ea38fc7530eb62742352c01b003a280c50d9527145d17e6305897c8ae710d4196911b29a10d7e3bc8401293d0d2e37e871e86571bf435a40318c1a288200dc5f913ee264400d875323ca24fc800893b11be21cc20686e90eda0b8c018835f13be0ecc21a9421249e364485f847509be05ec139832b0d4a0d2c468804500d90d7e03d8079079617e44fb899100361d4c8f289351fbe0abc3d187b500ee1bf419694d10fa60d043dc8f6f13b2376451e401b93ee26442fc803f0082006c1af87bf08be1a6c33a86ef0ae51efe1af89ac8ae718544d3435f8de21efc2fc87b513ee1e8c3e9801b13221d4c3b6879700f200f401f804100f619d4902869b079a273c1dc8e790f1637147d08f4106be15ca3dfc29b0bf227dc4c88753007600fc02086fd0dc21bc416d9401063e0fecabf893d11ca1c7c34d8674803726444fb801b0bf200fc02089a9141e117c17ac69b1865006e4fb801b0bf227743b3875113a626bc37582af252e1e9449a900b0c1a27bc17a89ca803727743b38741135e0abc64a8425054a006c00c87bf280e0fda4eec9d313ee18344c889f70ea626bc4ee91e493ef32544cb49dd945617e44c8876d007a010449d88df0f121e2c2e383a70b221d34aad89dc935f32544c885f9007e01049a387650cf21a6c37889ad08be26ba4e9c03f13a61e3c4fe49d3940e17e401f804113a632549a389ff0d3627ec3a986fd0eda00f4020858d2c2a171c4fb8789205a27e273ac3ad068a0da2712c045233537661a894e2940f1d945034d91886a0ecc2394a018c4a44224e9c03f0f1d25563a9836506c646e22fcc03f0bf225544e9878f1401281e03c803d008201f450349d3992a17e44aa89d3148128ae01f80410d364d1a503c58d26da164a4e9c60d145525b64e9851e92ab25b44aa8a0726f530e621094b2944f07340e28e9e943338ac0e48e00941721c444794909413080478e49e1947a27441d489e092db1c5c03c803d008201f42c68a070f8e282403d80790796289c0d7801b02be281c38b87cf0f8e00f4020858d14161f4432b8a19060625b420f8f711abe264451e8f151f2e06f47584a19808200f42c68717140e1f1c32b87d100f601e41e58a271416286251ec3b30772271a50cca1912d9289e01e80410ece556c3a68592943301ec03c83cb035e006c0af8295083e28646fc84011c4928462008c389417281c9294a098be6157c2c987610fb5281e01e804113eb1cec3a2859293db3b5493f8e9893b7188c9e249d38a02153a4bac3ff13a517e64ba85f913e9267e06e930728f517e64ba85f9003600640d645f992ea17e450589ed13b601e400d918b17d2058c503899f029a4ed45044a0b9416325451d860b144d282e4b683df12cd17e64ba85f9022a32543ed45f993da) (ReplayFast.packedGroup 6 0x3cb43a08951128e237c1d986ed1fba2b4c3aa875d2842301c56a869b15b64224636837726413f7676b8fdd14d20fec2b95491876615caa2bc3512ace515c3a687410f1e129cac0545786a22b3c1a893f18c1a2b5a24dc49b005d485e1d983290ee61d4c9d0925d0d36551a796c35127e22adc79693f106a2485c3a38ab7086a4dec57154478c0e2b02a00c42915914fc63a3921727e210a4a005407885210ac541540188564dec54153f995762afc560906515892a1e5478a910c0a2a1a9f8c42927e14fce2748550a7e310bc5665217a42e10b42148a48a42f0d445258433156d40ee1ba903a9fcb101c14886e92b060f5a469c19511a6402c90b8fe4a12739ac84953c58cb64ed60c6810713954ebe14d93ab8de21b729c9c7672a654db63898d36a6bb0464942401980960062163c27f058e0d029aac21d04854ca628d810309d2061c9ab93f9047a022a465c17b11954c7607e804b0322272a3ffc89d0ffd4c6e08484f10a95058608f81609da30434a2b49df868e0ff43ad89de944f06cc5134e179c2e3b440dc8e82a62b00a401182aca61f46acaac80890aa14c36043813f13a94c2e58d862d164d4be61918966a5ab295c969cad9032a2c9a967d0bb0442549a951c04f04fa022a29fc5410a7e022a94bc6cd0d92012c02885368c7b50ec31a863d15f549fe316863115f14996598924995ae110456044bf81ba12fa918c779073d48b674781b91c39487618582b50db921363b38351082a2132783c245297d3b7e1078ed481cf05344ad40e585c619ec12592231c66469c07380e51dbe008c03f80f902be3c1c0d88ea497c72f8c438520d868e0ff41eb520b87264e22901c7d127ad202e405926487070e143b3808505020e0c82851f588660d143cc8559029a246c438926a87e70d640d083f2a3e704640d351f18eaa56521d6c3ad0ee61e328efc6fd065a1ee44868720a39b103414892d2a38b021c90651c385060a241c74bfb8dc62fea845c6eb211527564ea858e9fef10bc8468ff724f147062ee8b368953146c25442c382060b0c170d44d05c146f607593fea37300cc07990e2a33f1b8c62d519b8eda186c3db517d822207140cd4c37865a0c8461b4d818256163a008c03502e603d43f0400d84ca004440280c9001600346c051798222167c4de516988a248728aac27f07153dce27185311ee5252e30d894b11d249bc564514d8e6e0f628a3c7d126fe451636487c6a25f10ac897513f8526100438083290dc21a8c440893d0b9e44de396957ea25f100489b512989e215421b3c04716ea0d9a88ec49f027600ba88cc5030919444609f80290485442e37787a10dba424c1558901005d43fe081854aa18713a42a550c188564c2a85fc6f1053e104ca828241233e5362855c25d04be022401684caa0cb1dec25887050c5613f42ac90650a49006600c911c83ff00640ff5091803245a2250c0190941412600c9540a08300648fa502d8032473269ac0191a6936be00c8dae8a8700642a1501f803252ba79dc0191e753c2e00c8f0aa023006480841ab803206aa804c01924613fb600c913e9f4300648f94f71803247c27a4c019259d3cfe00c90089e7300649244f3380324a8a780c01922f134ce00c8d329d7b00648be490980322422758c01922213a8600c90c09cd7006485545c38032170a732c019208138d600c9048805f0064017408b8032022a6ecca85064229aa6e2cdf305663d0a224d35d0892111465b4d5b9752283e50789229a571e7ca9b4cc3863650c264ac7450e921cfc7ff47bd8f7a55fa642c7170e1e096263dc01909de442a61cd11903a206fc7514bf582de053a5f9c51b047a511a5d0ccc3010a08fc0a3460f8f6a183a057c26b015d2e6607895d6970f1e549aa45678e9a159a520c7b5275d256e3b9895a8aff1d242bf4a3d8f422e8251dc75b2b51121e369848694731ed4a954a358c5e48b2098c16b0261038607e80e0807f142401f4a2f881a5662018c4e500610d9e1318366945b03ac7f64a2b8ece482a1c5c76707150e463b383908e7b1cf439f873b0b0e050a221c4431ab528863ab94da938313644e04a1b8ece52e22ccc3470b31239e3cc88e6942b1b948aa4a0f8eae4e4a503c7571d79280e3b694a693ff10d4a5b49fd8072470a4fdc767275527e6240930e93ef00642798287225127ce0ec86c28263043409849ef85924c324f5c1d302d604342d188ab27e1279e4f38f291e6a075c71749e793ce3f240df8e5693cf070c0e08e4c8b2b3c8c2338f9886df1bc43b284a70f1e08a411b836f0b2a278600c84a70ac6170c85580b50a3d277e3bb93f293bb15ec086816b262927660bd81790f1908ae10c822a93af108421283e7071f1d9c1c749d3a25e17624e8c0fd0a9d273e04a949c939700648a249c7abb62c9a4e2c5a3290502be15980af001a08b24e1c18b2c1647024dfc0332bf126f60d88150937703b4afd49b781da31ea4dacb4b13672bc43068b2c9363102c2068a649157201c45580cb001e12ca4d7c47b09aa125a4d6c189238926a60e0820681c314c407049a78b0a062c5fa49a582e219243f849a3a6ae02ec167944c93431e841a89090931712c4960408381064c6a4afc7710dfe12c434e88f18cfe23c4292490780323f6c89f471981ba1c6422691bc90f7006438c8785098e1a6464294c704aa))) (q (ReplayFast.packedGroup 6 0x439638b8d369e2b43940cd4e55836606c47094cc3884a304c2104b979fea10821bbc37723ad1e4e3c98e548c2318445cb4793aa6e1c5478a879f0f261f4418d8cc30a021bccb16c6dd2c5747bc78256298afa106a77dc60714a9395672a87929d9714043798f049cb7396c8bf4e558fa217aa708cecb1caa3842745cefb037a3a2a9d1ca5914a6294452793a314b900360b7800cac4f079ca1e54b9a97207bab12d0e10f1d54de3298e509d2753d4524457d8ece54dc2be9088807b00f474955db8556038a24dc9b114fa1024559448d9cd6126c2465239a7a20fcc91c55d9abb6576459355fb865207ea78acf150ca617aa1dec79f024e57ec1de5621ac424eaa006c3990019588e0c592faac4313ac86e4e55837a3952b0dc0892c35587e1a9838eac3b13cc356961b810a17c2835c3bb24ee17c2642c21b19093a0e74181bd03623b92166c2cd20d539a650c953f1cd158662058ae0ac2f05e44fe55a9ab52270aaf4c6f1173556a61bc95ca9e2b194c78a5045929e107a78ac79f2b521c5418d90451e2954fe5088a4a9e2b56a466185010dee3c16253851e9d2f2aaca9f8ad89cd339a474b8f152bd23c12b0ac71526b1556e14a955b143141163ed87610dea3fcca2682c5208a02eab05ca4d14aa181452b54b58a0252d2ab3ca112ace102c54f42f5812e0bd2aa5c12707ca552aafdc451034d57e604b81190359574e3068a4c977f170c5df491b8eae246cae94e5f88a207d272ece5f1cb957963cf818526a5575e27284ceab97062c8d155c78b0a3042ad4c7930fa23942aaad277077617caa28c69f0e2e5552660c3a919811e4e32987da8f23025ca2847278f221c9c3c95599a8e207d2ab9d57308ca11c479355739f02119c7884bbf8eca55cc0174bb78eca42da18bc717062d0ebe1968bbf07662eda169c2d3075d565e2188f68891b00bc2e1848cab2b0614a3855838dc24efcac04ec982e63b22ac0c75b2afd559e56d8d0119ee419468354dd84fe537419d50e189e64382a9bd19509e646aa733c6ed29a53976a9b8e5d02de399a952d33729a943de7ed90f69d273c3478881d51d2543de18d90f70be53a9e1f6874e9d1313bc4b64e059c0a3a9a707d2a5166d38062ac8e0e93db38044f64e5b86520cb472d4e03808a380a70dce1b03723a22aadc4711c2d4f267478dff838237fa8d5c6ad05064f226e2c69f0e2e46aa4f6c9ed1b8a38540e88e809d5b0bec19d4e839d0606dc7565559836206ec0de8ef6a9b33ae40db8e84872752143c1869f0725397e0b98e5e87270e4c2e24e059c0a53640e08eacaa8f043c82f43e18f3e1f041f0874e973306f45cc4e03808e010c7015541809e09e40454ef5847e138201ec03d1c0b53647024c399872393479481b91d893a3674681bb1de954de0ba817302d63a52a99c27b079554ae027808aa5930864ae54e019b8a38040df81bb1bfd40f681e92c908a954360e495e4a9cf09fc1428388a9c73a84806423384660e3aa6dcedd1c5e07147514df7944e37daa6cc1b9037a38ea72fc17902da397aa62c45303e9385e5138e169d57531479e403d807a06e475554c5a8323d42392c4f30be51c8e39286af0e454266370875321321c92a32c6e10ea6571a84cd0990f494f967c48e731dce3abca328f8e937738f47898e7313763b9a5d6c32d06522eb24b6c96d0aa1470e3b391c320621ab2237c31f08de22f2730cebb1de20714722446f88de11ac78e4e5b974e18345d64df79bee39840dc8e5a89c30144270808a899304440e493e482a704340a94489a3a213242448592a9734dec0715443830651c2765c1c103723b2a9c9c049288515f62be9392a7e703f49f954b782061542a59c6210c2e2cc2a57c5f30bea165c2b59289922a4a2409154a789ca16cc0c285f2888b11042228c1ea93f0784361549d8b0a4ff21bdc76706f61d3a05ec2c90179515e7aa82651edd4dde99989aea47348e4017448b8ebe1bb42459194a5331e142e043b5876a0e840b8878c9c1f197434e8d5a9c174a6454f83ff14c938067438ed5037238626e2cdc5039606d40e38e009b8b27b40d981b11c150036173800c944f286451381b1036e383a4f5c52313d528666e28a271431371670a8e8103a63b6a15bca4704022aaa158c2b705623712460ced711814b060028b4891832b1c4608b110eba0f7c5a248c191821d7456391750fa209245a250e9876643a2460c75d0e8e23024c5c249159923065638a79166a2d14002877316920ecc8a88f2b21d221fc1908a5b1182237c54a941d2a062c7c5958b010b9a4b044c5879109562cf434d8690a033186c58c4fdd8f360a4c38094c517811fa614883ff22a21fa450a4ddd8dda0ddca734dab9b565312636cacd181f09245a6475d86a22b741a88c6d159e2adc56f83b30eba2b643b9945715c23cb43a38ed714d23f746078ddd15a53f7619686e31256248c49788e51fbe400488f8bc1211e4e3c5688a852a1a2b8a6eec351156e2b7c1d9877328ae2b843a68741113e0de41bb858f2112171c6ee4c6d86a22adc56f83b30eba2b64a2b8ae11e5a1d343a086f31dae3fcc53483fb065a11cc44888df181e4ddc569475d86a22b7ca2b8ae1156e3cb43a3874115ba1d7457190570fa22b3c199907314d22b4437f83b321160cb448b9001203211ca3aec35115ba2b7ca2b8ae1156e) (q (ReplayFast.packedGroup 6 0x22f225ac101030a00543c984ef268a43fc8399391096a27d218bc4f320ed040600a87931376040449c907282031e4c8f389bb2c8a142c2978015062e1e442c995d70cda146c4ee810118660f024eecdf7144e28647068e8b13ba4f224ddc015062e04043cf89bb0e2a268a3e3c1c1037a384a18bc0150f260c5c8398939062e1e4c38a84ef002a040c2c991e70f3e4d3c4f8431789de1e4c00a8791020614bc2c991e72bae4b642a58e050a16591428d8317007e279c13980f50f8e48246d9803e9273146c29d89f50bd514be00a879323ce040c27789eb2bae14bcb068531205624e44fa80bb0a7617aa4f5c793002a040c2c991e70f3e13bc4f58715269e56144f8c939017527ae2778793002a040c2c991e70a9659148f3918727451f1e6fb8a27143238340b98e8b0af627f23c8c01501fe063c1058593802a1e4c8f385c717d227c4a3196450f8e164c6fc810106760cfcaaa906b05960ad4a73853b0a36575c9fa956713d5164e0c88793002a518c3e389f117d20f141e587672c363c0c29d851b27ea164c3c881ee9bf31e4ca318df908d927ae7df8e491e4639ec75f8fbd1f6e594407689ea9bf300546fc93190f26518c3e3913d1c23108420f82d1071d1f1e5f484510f8e397a6fcd46313e21e4c5f480150f3e07bc9fa87150a02302616294388cf308dc33c4bbf95ee2c143058afa93e30054a37801528c6040c4ead2f703dd1f1ea3393f4856b1bd49bf4015802a06143e39344802b0ad44ea879323ce0054b2287c72c36504c835834121b2462417c86f7193e3b8439d851318111f1e00a879323ce116eb229186856b1e4c00a91e72c8a2754a31845b0a76479c8c3956f13e245cc15a90d923120c2c77086f30f8e11b24f8d3a31c0a0a54238803e93ab1e4c5f491e7002a59144ea918720d5275622d94630f26479c00a964517d214ec2a290d508a2461cab7846d227a1f1e822842088b71e4c8f380152c8a461c2f543179c2238b201fcea31e6a074c7174015802a489c3c991e7002a00fc18b94670e2a41cca35873b28c61e7c22d961b20d6535417c87c688b7519c38a90730e8e116c8f384ef266a15ac4fa85e92056275222dc0fb0606116c22a944124f9275683993f7266a479ca35810928ce408439d87150a6e1b343d5867304fe14fc19f94d522ce43644a794ed1cd237e44ac49bb89de3fea18bc3170f26479c01f906b21b2005433694630b8e06a472a47c7ac4227c2336d633231240ba2c1cc1121ed0c5e01f8547023b179c7fd403f802a489c4dd80150f261f1c18b803f023904a690e8942807f14b42988541007e160c8dd403fa0e627d402587450e8e519c3cf812913aa115481e830b061a00fc3368bbe93ab15ac86c89d4862f1e4c08e84ef0f8e1c543c991e7127241cc3a2874728ce26eca3180150ad627d42f4902b260e386c3568c3b04fa587418b812908aa396e1f2846c9c371c5429b86cd260e41cc39d946723ce19cc811831708aa27548b383e50a7e505c23649d583f60ca49f249bb89de58ba3e3c4ef28c600543c985c70a9603f48f38e550b06479c70d81a92bf638122c1d0d9035111be212846c875f10842364391a826082a1c4d2670f95005600a8793023b44f418340158b061e4c8f3811d28c600542799077187611b200ac793071207a4a1f916917d2479c1c890730e2a1d1c27780b3127226ec91981ad0676590472d801487231e4c277854b1ff64a7c236438997d21f2ca33873b0e8a1f1a08ec7930b06479c1c884f320ee438461d811d07121e4c8b48e0b1efa45841d78f988723160c3c9916917d211bc839874728c602cc4dd8391032241424ddc3c51376150423689d5067526ee74b8b3688df160c3c9943f0ad6518caec86470bce152c7fd929f01fa11bc4dd4391a0a246dc1c849d5867e09fc5db45838f26160c83987470e8a1cec4ea946708a225f48e1913d2cb11f1e4ea87c72b2a435407e81f48f8f596c0f945838f26160c4fa87cb0f8e114436490710ece1eac9028420a0e31e4c2c19070acb703f42a5497d92fa1d8420f4583a8c61e4cb2d8583227a1e4caca84eb23ce152c07e80831cbe59622c1c7930b0659743d586c90f9a11444be565da8c61e4cb2d85832b2a2fa44be95bf1cbe03f486a565b8b061e4cb2b897d227a1e4cb2b84eb23ce10842a58083129d41c64fa87cb0f8e11443649071083d59664a7842092fb25f420f565788a24954933c7cd0e8e499ab2ac6e10dc62bca692c6e11a4a55fab29c1e9234d594626e84d91f95593e0b981791cf1395672a8e1a9d073a440de8efe87c73a0c1f15577aaee3c8ab26d3550db9587627986ad2c3a4384039827d177f089c5df564ba27a57626fccdf92a1d59262338f828ad352b42b4564783460d5c017564589e6587435682830f1d590e52e8a5114920f7c52556419abe29a42068ae0ac7f29543058a5084af088412b42c58dee0b1436e563d82d605d475d5639ac723e42b1dcf1308ce3dba16ec6f705b958e67a8867d1f112f7e3648bdeac6f0e741cc8f9eac6b3b1475283951d7530ce1648c328e4b062c3925633860640ba236c46f117a3c4c2368f6eac63161cad4562fa38a17ca714c1b31c99386e5278a5514a6419452c4e0d9c52386c0d981b11c19536e739857b1f094e76165939c9cab536c72a8e1f03723a42a9bc4ef0aa1) (ReplayFast.packedGroup 6 0x1c0435149a587da34ca49cc045134923c63af921e800705c400147058e0a23c245ec0f1137d1d2e21895748daf1e1482046d19f063b9c0e78f8e8c232954530861b14ad0f265c9861117050e1e1e481a886e30dc47c042c5a89a0b121b8ce391e19087e52880a594aa180c52b40a1814256d405240dba27a38b2052c0a1014a157c06d913d2bb2383405240db98221f64695837107890296adb80a181424cec36883870142087c05285870bbe157c08194b70a2a3d1428e86d7012a14cc29888bd137617140f580da8daf161c0f785b50b6627243a585b114890e1e36883871ca91b469538387a27a087e3ed80a1267602942778f45296e0e1c277955f014202940f784ef1e8a14cca5b85150f3a3022050c21f014a13bc05091332a6e151c07e81ef0b6a16cc9fe85872b5216c636886d70a6d028610f80a10b0a2f7c2d887db218a15ac285818b0b2e49cc49c8cf30a62006429080dd296a09844f38bab1f0a50bc7c449398142029410f85b124e6161c2af81ef0b6a24e44e446cb8d961b5c28f45b189de1e748bb858727ae3174ad4421f843e0284706964a843f0284052821e875f29ec534800514cd08f611e9628843f177c2af89eb0b620ebc2a8808100de03f40f781f30b66057460887d90fb61e7c22896151a561ea4785821f140a3fba2d8c53d22ca0e1e1c385310fb21e0ca1481eb286d0e1e0f785b32b0a1f62050d2a7227a54240504377820e153a050c0a106ee30cc67940a18fb60ddc0f580a50f52028406e80d90fb21e0c3e1879d009613bc29894330bea17140428f0104ae08747a3908881431e740f587d90f061f0c64680a129710dde0528c110fb61ea40f7815b0bea4f9c2758670814b029404e83770316046481f96230b0e06b41c3855f0bbe0f242d88cf30a6614b43c7935886ef37dc2b580a503ca076c1bb81e9035e036c4f840a59bee0ddc05289dd0ec24f5c3d582d5299127760528df70bc2330c08c89dd207d38362af844899870294aec933b1bee02942af8e0d0b6a330c168878e9c1b4c640fa83e51c2102961bb913d1bee383473480a52bb214f48b240a58b0e157c70d811903ea0f940d685092bb2161c97f80a517be16c429b4e699bee39562af8e2c9c1b37dc2ef83771c1a1e0c6a491e707ca079ca1b82130995386e2da83c9014a5762706ce0d020e386a716c4492bb1386e6fb85df0a9d38361bb8df98c4a46826fbc3771b6744f49534d1383ce318606d963b1f050e4e34690aa86ef0ddc0f481e5013a31842af87d90f0650a49bd869f0f9e0e4c07186c90106465a679c0fd2b3d31861bb809d03d21f643c1942926f63234071437786ee062c81f96230ece0de42af8d2b0fb131763c187d898231e9c3ed437798220ddc619d4850fb130463ec87db0f3e1e0c3e187a70f52552a1bbc37713d7157c4b6c4490a8d0dde27783772b410f263d0924c86ef17d464687d90fb602148e287830f4e1ea4ac284c10b5a4b841bb89eb12d90dde38a879f20360f2469582c106ed2eae4c08c5d0c362eb2312cbab0c4a2c1c30d8afa8c4b18643128b3097572cec57e8631164d27f6049917c93e33dbc7398f832be63aba4f5c79d024e025c1e084170359279e79a8faf1f1e3f3c7e980f52c2d277604b8cdb082606b24ddcdbb2b521d0ca2688bc92730e1cad48c130d961b64ad748bd8e860b1616280b88e971d2cad444498eca4d6a052c1190b0a06b4ad480a50d96147a21ec449117a344c21e8cf2917b11246304793abd626723c8cacf244a2a8231bc79124fe2bec31b8b188f232c94598862b160d19de8479097069519b629d946e847b08f45db459386520cb45d54335866e0cd4045458394ba291c9128a4a8a5f14bc59d94b3164914be98594b3203111be560800515ad0f367ba825f06a60e2a1d7c107286104769b08720802b00540c5811d268908ae1158edd1d46072479a439181fa46ea115ce83036206dc766411d8f2644f400a85850f26479c08e831718224d1c13f94d4823b08aca31811d002a16143c990730e761c549ee91e7075e1a6c279964518760e44af4846d07f6108486c89b503f60ca41f1909914bd0ebea31811d002a16143c9818b238e571c8cb9347252e14fc11f828108dd0e461e691f2845700542c2879323ce2fa411583170a5d08ae3c9811d28ce1144a3180150b0a41cc39d91e7045613cc61d91ab2bd20eba115c793023a519c2289463002a161489e8c11084211b41e28381268d04763c98015023a17ac0c5956b023a1e4c1158583002a062c1c8458397d241aa2a5c317230d04763c991e704560c5c2a591870239152e00a85850f26479c11583170b0514be608833a845700540c5822b268912d6921918288b71ebc3d8873b228908ae3c991e708b61e4c8f3822b09e6020c2a5422b8f260054a3185870b0a062c277854b253e152c04091e72bd219dc888838708d904862798b9a820313bcb2d4077820e1954acf40158f26040403b8185096a0054277853b0be501de5f49226802b005429787930202518c2c995cd030a058c011962727aa0b2403b8121057e0fdc15784b5213600a483091e70b8e4c4c1154593a312489caca95428457559c7a18f591f3239ec1158ef28a5f04049138101030a1e4c9a28015096a146c4fa87cb2bca1d9c27785f30a764f5ca3191e70b8e11441e2897d2ace)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cec58d8777155625844ef8e99138e29d459c8aab0eb6109468b8a912a4a33724e3c75b16762c6c3bb898314322b0c1a2852f164e1eec306860b128e2bac586886906dd258659c8aab16762c6c0c98b2712c229d45a98de492c32c6c4ef852f138e1bdc59c8aab0eb62cec3bb8b351d2e1b84a8989609e4315849074f1f87525452785c4a70eca534a74bd1dd1d2e3bde2808a3c9dc3105cab24edd9f763afc2cf8fbc8db71b8c36d4c7f869231fc9184ed98d3a5192761cffd2bb13a7674e801516693b066ed8ac29d3f1f6ca334e9daa4617ac59b85c716762c6c59a8b390eda1bf43a986e10e863a7474c8193164e244c965892322193a76297828a9d33544ca8294fa9d2f1bf49384d2f8c5634ba746d59903e539a63a68e689d1727fc1d48c529c97392c7ce8f811d863d6c006c0ef00192a2617482ed1e9d12362468a891e4d3a067168ed503aa3a026bbc6491aed3a260d992e89d07099c1388f5096e30ee41d48b709cd33e841fc40a78556029a514c089010a28a267cccfd0b9a33e270dce1b1db23c940e38e9c9cab13a48f44e4d89d243726c5cf2f036a3f12514ce65145112365448d8a87eb4d0c1fa82ab091913b627692a29c8f03840138e9a9c733de472382e71ead387670e81b52b11387677b81bf1c392a2654495591d1e070c7434e2f821244a2716c1c9039e3a6247acedd1c5e072c794446391ea3df42318f82951306d40d88ec293fb27f454494449c4f0e5c5fa4e1b9d823a32708c5c3241e00ba706d131256919e637886788e871d0c59b4dff8b922c826fccb130b9a2c226d9c1031b664d5a6fbca7b0b9a29c26d9d1ef2645362e76d81c71d3d35de7c5864f1e2135969ec935528f532863a2858a972732845c94205840a2b72699d5f5164134663bb8779157d342e37086e514f9330e5578b47080a2b7263bc10325ed103e5eb840f18ed3286324864b1e49324636e944d27751f1e57087c716951e2e3b691e30f151ef644f87bc8a9b1bf42a68600991b2cd455594a5158532165528c658c062aa262eca6f157a2a94a528b109867528c5524c11a94a2922604c34707fa53aa5c9cf270c9e3f125c5c7592afd2e1637491cc926f10bc49b894510fa1f8c7f24b8397062e4a3eac08719210a7614e802e8f7b1ef43eb852f1f791ef63ea87bd167210342058a75217e2aaa3eac7d516af2e145c58f348f7b1ef45ab96069757236c3004b838c92192c78f4b578f7a2e0c5ab4b939e42193c7dc4b858c92192c7984b8394224a9caec8ffd1abd2d5e3ea8fbb0c9e3c8a5a9c91312691ef6a9e8b3915b22cdc2978753167610bc3de8b349483100456c49df966e2f544ef8d651a1632846bb8d8b0ee215643ab8347085e542a4efcb1b15562b644ef8b3a8a9303f42a4454b8a9649e24f5c9eb16892866a948b3a84670d4c11949eb95ba4b0456349bd816a12324b6caf10c0a2cb2237c46f16591f1e5c28b4e8e872cec561800515b11cce3b6842f068e2d5c7f345cf8c0e34622a5c87f10d211f2299c3b3077231921e4c4511a910c1621585ce859b180c52840a1814213bc50993350a020b343798305290a0c5c3ec84ef26e90c163ce873305f30be418286dc862f3f6c5129276859b0b3405084ef14261d0c3e3933502120f2429892c512da0c5c29991870be914cea768fda879313bc50993350a0214cc2a584ef142652143eb936b18720f224b6c78521764f4c17f833e8a67131c3888536859b02842778a130e861f1c99a850112da14c429980dd24ee0cec16685f492db49cc0fa4743814213bc509810913e242ec99a896d254d0b36a1b8743059925b62a580a08e670cec20b873308ad1f1e0508185009a31ec13f84ef266a1e3c2fa47338f3e45243e182cc8d9707347134671a2d60b941748e3283a319c40e881c70396384a0e8ce1f03a23a42338ce4d1d8a071477c4629960e2c0c56880051575189e23d84d5096d01f603e96491edd184645284b68afb27ac50c922d037a37fa1f0c1af041d0f66416882f103244aca2c8150858304444de412186861d7479683d8807f048401f421f85821842090c7c72285036e08f92848143087c89e95d901b613bc0c585f50b0e1614050853d07c214743388121254642ea1f0c5850dde3a22050c0db09de062c2fa85850142087c1078f45266e1b2c95b96310f0637e206dc3e10abe087c06d43e1843e36ca1c3c38715fa18cc59343878c3a189c57d42c185822cec31a8b26858318743148b30847b29745308a4b000a292210fc0a1047a087c1608b82843f08f4050821f05830b042af87d918221e7c3c195a912da131c5a942c189de020cb128550847b2e4c2f0855f1482028410787d918221f6c3cf87831a560e1c3d48bab290a1c541f0873324c650dc29586dd211215f411e82c123ad2eae3ec85e12b3e33cc94f87830f3e1cccaad4b93948202845c1d5a109de17d40c28191191a083c3ec8c110fb61e7c3c194850e2a1ea4aa581292ab52906050821f230e582a10fc0a1043d26a607689a88f7b1bf43de43cda4460f32513c1a12c8d27c613c90a493d7064c51349e781e2520a4eec17b22f126b637191de8237046c4d649bd82da26f2437c63110dd098e13192ea937f1e0c52044b581fe12d20a9c16b02a512a627484a8893b140c24e457f8e8a15fa4ddc2771909218e37188628d47) (ReplayFast.packedGroup 6 0x41c684690bd0ef22b1274cc6fd0e122c023b4c76915a535de08a8b16836b109c0da4c939d32324a629c3fd18a50a1e0408286818318b40604a298b8e35da50dc2891451059e0b38a1a9c5b06dc716473387fa1cca822c701208933ae3b68ceaa0db19549b54e4d8a2639321dac7730769274e0bd89d29273167c49c506b8efe47d2830c6ef21214116215906c8c2318443f05041821a504281ed1fd0fa534c60448d30a05f29d41ff8ad88357042427781aaa043297c2008a4a9e0710d455e4c9180ea01bc2a842d385a63242741c6c3071d2e5e2108b9706a2533caed4c05ac6a0e5c6024e1fa776587c1564b638b86163a1e5c1911e060f2a47ace8328ad06d647a81bf036a387a5afcb7116be0ecc5b14e95984e30742e68c20838f3a540e381bb1da53a5674a81b51d09407ea4a825a9ebb3d74b1b8ec48b93172466b4d53968a354c0cb501b81020214893501981420052082c10504194056043911097b3170c5ec4fe5a472068c0174fcb8eda4e6c3c649d5a8de2752134c269272533ae3b98cea9cfb00d401c8e7c980b0e747aa443d8a36522a1f8c43d03ba068c9e883f10e8e330221ec5bd00a210f25ecc4a70eca16425e8d113027d259e5e88bd91766259c60246718ce23e0c7a882ed1c793ce629192b49e67135c26d8fca887b4dcc21e4c518d1a56ca61ac47b09aa50b425b4c2b9902484a4efc64f18a10b8608182e0887b16fc640874d1e7103364ef843d019a30ac1248c348b83157c2e04ceb8ede33aa518c189146135e63d095069a0735e42178d02998316f40288f3299031cec39f85be800701140014533990214cc6604f7981fa3de2062c78701893e86346808284bb4964833831281c7097c12e80250102038a0a3d0d1028d3de62988f529eb73dd4833908493e34f7c4f882269a9710d43bc913520e9277e21789de8e371a1438d4ced99da355261fcc2f187e0f7c6124c3d966e04d461e4147828e05149498d4a9eaf4f446b44f5389c6153a7a7d0d10fb53d1e905858c992731a41d98c92990314cc6404f0b830e468a760c2831d431bbcb264e9d87723ea274cc3a90772335a629c76d07720d1c21793a718a5289620b8a2499e31bcc77b4c5fa38a4c0a61bc31f0e45303637f9080981711449cc87472a0115366888c0b168a317c67892f91b1d0eb63ab83ac85a3129c3c782d1296903062ac854c817f02fc60680c097bb30dc5ee4e9786422fba512ca2527a23a822aec69d076610c42ae4db187663a5a64ccdb118d60ecc64c4e97886211ca72cd5d7222e13426f2c4310e0e49026d8c3b91cb134a6389831892bf18ac4af4ba7a9ea28645d34cbf9a520f7c65f4d5b85220a4c5d84c9ba37e301a143c9f1050e145a646d2771fd92fde9ee93530e8a16422cdc4290b3527863a9878893bf10e4ae4499f8eb21d4c67e467f8df61a74340867f048a12ac4cf459b8ea6166a4e3c78f17ee08dc261491b8eda546a3dec88106091ad600a865a8b370d242cd94a08ab70d1c48d44c38dee2782241c7bd1636120c56184c315b211449cc869f164e1d1c5998b370f32156432e855b2a022cd453a86fb0d3a1ad46ad8911155641ec9c689411521156e58d87bd0906130c4ef8ad889872b0c3bf89c7164e15645618b37076610a41a4879b0f3e2cd4a7a8a750dea130c599865d0d3a44146468a911556114c2ad44c395862cdc59a94f514ea0ecc21483490e2a260c3cf87812a062a441498701065251b486094bf15560fec12282410d322e744fd84c31e920a8480f49c795860d2459c8b3729421d4c214859ba02a36342cd887112b5120e58d87bd09062bf459a86ff138e326c5998b372c12247c34e907b12221ad46c38a7499371bfc228870f0f022cdcb0487711586361c43c83b314ea2aac19686e50eae326c9d049c7966a2bf4593862b09fa156459c89c716662cdc48f875311de42bc3f186012afe064c74c45a5966e2c9c3a98ec089072bf458d8b350dfe120c599877b0b4a2cdc48f869d20f623cc488892b0d6a44e46d845a5966a2ce4370848316662b6457e8b1b2a762cdc48f93c1284d120e59a8ad90f7a1c3c3c0848308a62b0c54885a5166e53d49128db194ea3b5c55545a59b462ce2241c7bd0f021c3c57e8b350dfe2b643cd8b1b1d3a2c9c2ac84fd0b4a2cdc3b8848315860d24a7a83b3085229d49b68ed7090e2aac1e282450eae3d4a241cb350f362a441498329244a10ac5558ed714ea0ceca7084831b623dfc449921525c916962d287bc9b4710ac89f4d81a222163266ec75717c1326e34d8d928abb44143968da28ab71bd4512934d05361064284947b07bb408ca0443678d3a1dbc32e879b0eae0ee41a39139191a326c492855b0aba21f443383dd06d20a6414b8366991b1d5c9cb4b53922245c247fc55909fa443c47f4a1986920ecc86049df88a23a7a352c3450d49271e22885a492c31bbc78545538aa636041b5493787525582489c8ed0e391ef63a1891316762c6c3bb8e9d166a1bf449b8415214e2a4429787b70f7a252453a88e50dca420249bc91316761d0c8568c8d14e9244e5938961126e0d4459d8b1b0eee271c53a89df126a3f7c489951f0326533c54849df967228bc59b47bdaa0a53fc20981dd0f7924de59c8b1b16762b644e38a750a5e24da4e3c96116722c9c305860d161a3ff457549619672)) (q (ReplayFast.packedGroup 6 0x4d1a0b0c46d00fa0e9c61581f91b763e3432781611d5e25f47c7865b0b3e2aac24186870b7a39cc25581190312513c81d80d118ea2cdc5998b390ea6326c59a497d9f1a193c61581f916e105867c6864f08da01f461581f91b7601e40b08f830b2e25f43b38f2d27c63e2426b89d316e3196c52b49d39f1a193c61581f903ca196c71e80ed13a525f632d8aaa8bcf03b400c8e3c82c3058432d848288db0d740a2c3c500fb30ac0fc8f6f02f201f42f3835d16e207a40f38e3d1d5e3e3c8fa882d103211b41d483e5280a2fd44be8e73021605125b8c5e71ede30ac5b845e780fa07e4236920900fa07e423683e51ede05e461581e903ce38f47578f8f01da47d4325882d105e206440781311ce6396c8f38d69158638dc0aa865b0a42148c2cb96230bce133c7c44d69a3ce2fa40f38eaf07ca0e647a88d6904bd396e400845705c628b4afc8dec985730ac75781bd1f1d30ae0d78f8f038206dc0e18e3d1dce3e0c08f91b3013a07e472d81a4971305b40b98eaf0d8639ca1f0c3e1030204ac75785c71f1e19242cf8b0d1856120c5c4520b8232025c33294ff035947d632589a89c2b38545d14e7f9f520d8473f4323851e0c8c35151e58e021a744899550a2df1f4489e514d8e2242ec36e90b104ad363e122824b2176363a89fc40913622aca89bc5770ba928ce088839d029d1c1e383824b146538ce71983991c2544be61f8b448d6b452435a5005a226059276fc4e30d21277e0a6918488871004abf893d126a24fc42e900b2002110a4ecc59b13bd0efe4ec83bf08e9359627786530be93476086857b0265215637491e310aa0ae25f1c04d22dd239e2af87611a55234e9f985368f7b402c0ca842d229a234a394c401052644bc394872d11ce1ef25c5c7151722120a54dc401171523c6372832d10a623944784a938df63b62547c7d117d127fe0ca8be32165202e1a383fd085e1bf41d489ff1016352c44694768e671bf487945538e66171c1a383fd265e21a43ab83b90aa6542a358cd6527b209fc62b46af88661a92225c7530eda54620a5c44b0ef21e543ad834508160ea45478a9323ca1e9435786b1211a352c4a3894d029621a4439891d20024b341b5958f200a09ac10c822d0ae24bb4a474a9388961de449d8935127e21cc7ef900124d649840de9004951f0ea4205875b264e11cc35793b9111d2a161ff8a84951b21f43f191370609277e200829321f6402c446887f11be21cc1a4842b1b621d4ca5083b307be50841da8327064a277c23a4a85840253ba2adc76f0ab52a0e54b877f150a09245414a87885a080476f4a638d3a560a3bfca971506298c546877f150a0d241af8a910f364e142e6924f152a249400a8a8f0ab2185c68e47b386be1eca531ca6306be4e545484a63952e2a54541835f150a44fca7a87db14c62a1c545c55f0f0651f420c90192b5617ba2abc5590c5e234a1afca8f275a2a1454a86e1280e2a141af834915050d7e9c28a85275a10043d2893b0bfe0d7c2cb8a9886bf21cc54293ad270a2a348fa8a8b0aae2a4c1af8a9a95272a143cd9385137e1c3c549923d150547d68fa8a9b15061e0c868814912b62a5a8faca85275a4e141afc35f150520264048a2ca3d32cec3028b30a3c71ba43d249038dfe240a8efc65322e928565398ad7135a2ba2478ca15045223c28eec187030230aa83ec69f290a133214ec2a105393e962af85dd230216ea343c171021a1a1c48a4e158b42167c7d24cc5a0fa2b8a5c0c27b19892df631786391a4d1b2eae28ae2891b12343658e1490df4d4c0f7463b970218ec5c0886f0c5a18d45be51cd8ece52c2659c42d086632ca68accc919f6166c69f401b9992345400d8cfa994b1dcc9344bad975a32928e3c799168a2bc45648b3f065213e43718904a3872b7456f8ab70aba2b6a8dfcb1116262af42ae8b0ea36f2ac41248a9ca3571a6c34e9600a1ab435456751a1968a29ec56494a51561465e37186eb14f145f6a7c8b44a2f31de45245177a23625423d8c4170f6145c697d8a2a8f631bd43d8401b8802006a8b5cb3f15922b7c58186831641376e3418ac695332a645468a85270a2a0c6ed8a8ea2cb2d04565855d168d458604e9156a28b29748a1ca530b36292289fca8b150a0f7c54151358aba2bfa899cb1d0aba2afa898cb21157e2c241ef8ad4a24f157c9c4463b90de18ea88bc391007d443e2268719210e53fcad24ed59daa2c4a886c47b096d44164ad8ac6a1ef10e49c050dd8dc21b9c57750d5957200145785097886a2b2a848c76d0ef22b227f2d0971fca2982753c1a911d71e7c3e08ea680af23ac02b4fe5a122294c3168a549a3f4f447f24b7f92b657c4927463b9a3e18ec5bf4c39a13a30e22d5d2ab23590e8e3b883b3029a16ac1d150b38866256a64dcc9b21571dbc74350a58f42304c8d150998c5a2afa84bd091164a18bc59850918c6a18ec58c508fa16607ea76acabd000a2b4a6aad28f1aa93a1e37d954e8ab7197434e855a9d03045458a4e2d822a2c4a2b6cb170ada2b32715c3b3168934d681194dd28a10a8e3c282a31a6a4e7a70ec42f156d3866523840b14bd38562468e2d1d0255647434d57a51e355a365c1c31d01072e36581cb039e070c0eb8e1483971b2c70e8edb039638aa365d08f1c321b2c76a4e19836e070470c508f9c3a3c9a840c42f1495) (q (ReplayFast.packedGroup 6 0xe7412687f510961f8441084df09ba50147c68f85134e39ca018c1af04c2020404480851cca0a241408f3d1ea2086401b846d1e2637b47c182031c7a004c0f28ee7006205ec0b98f8d1ce6269c08b8f85090a1fec423824f13c658e2242cded012203c4a2e4031835e09840408089010a399414482811e7a3d4410c803708da3c4c7c182031c7a07947738f8f01e23e44009803110621fec103871f0c9a142ca9b8f8c8063011c42387ef2672093c26f8f890cf600c47c6420381e23d440238f91011e0bb4a258805108e4a1c127839d0cf658e475780311f1a05ec101446d8026175a222ce7309a613bc27484e31f1a3e146e38f8902ee11ec291859d096637d445341d99dce3e3c36885fb03350676009818126050076107801380263abc00e816903b23e340bb8e73022e058c0098eaf003a07647c6817b1e2605f47b781771ce6045caf381d900263abc00e8f8d02fa3dbc0ce8ee71f1e17ec0bb8e731f0635244e4837f07d348ec93241d9803a004c7578dbb0caa3c4c0bc81731ede39cc08b81d9003a195478980131d5e05cc739811702d2058a0cec01d02d2004c757819d07d23c4a0cec19d0b2e004c757811f003a01a46dd817902e62e244e98f6f1ce607662ee81438b6a16bc0a1419d80263abc93680d181a23c4a00ec46d1e26118c2368f131856004c75786471f1e17ec00e839b1c7a12240f58f8303b203742b88499105a2094421819d088a190a0ecc4890c8e11b47898c2b03b23e347c7801d073638f42fd84850b2e177431f8d1b11c232fc413819c8ae33c4c078866d1bd912262368f1318563e3c2fd8a54873703b470689a8803b3e3c2fd846d1e2630ac52a852103b23e347c785fb09de11b40098eaf030a01346dd8db91b6e12240f580fd1f06007424285dd0b6a16bc0ae8d4918c20e9c4e58e65028658e434b8f511ce6337c6be8ceb1a8e0e6c3aa878d0ae24aea242c0131d5e07647c6846d1f1e17ec00e81eb1f0603f42778185009a058c011915717d2584c63089cb1cca58e434a8cdf2b9e121200ec1eb0039122629081d91f1a3e3c0098eaf1c7a148cac88f8888db076432a8f8c8197577c06541d980263abc0ec8e7327ba004c75781d91ce61ae44f985c708da165c7738f8f0bf605fc32385db0baa137c26d84d71f223e147c493fd0b0216242dc8481224a431424481e1166242949248f828913004c24445db80263abc4f98ee71f1e231c3618843104a165c2fd80131d5e191c0d781e1033a19042178f828a1f13c495141d98b8e196c28785c700263abc02686471f1e4f147c884df0bb6165ca0f8ee7023e07648d945db80263abc9368ee7255e043c2fd880d104a4f0c0d781df0336024c71e450f8a1e4abc77386b900260404757450f8b8e196c7b785e71bda15dc3238817115e176c7c88813107a004c757818101fe13c428745e78aee191c40b88af0bb6203c4178813107a004c75785e700ca03c407591371e2638f42cb81df1c8e3e3c2ce8f888bcf3e4427880131d5e191c24c8f130302041c287cf3b25460a0c7a8904f1e791266615820687d307648764101823e076490340138202191c08386551f1e3e340b8859f07d23e142ba84db0a1e13247398ee70bce2f940098f370a161434aa48dec87d33e3c32a8f8d0b3e191c6dd849909020fa473985772612143c77384df1f22198c89280a30d0e06bc0e980e11c790fa624c84810caa3e347c781070c8e061c27083e90e7a57b474d8ee708da132426f86ab1f210fa67c786551f1a167c0b88e3d07d23b9c2fd8bea87d31264083818709c2098424080510caa3e347c78dbb29020464657856b102237b401980eb1272137c7c893c50cc651a42769125014600bc808822707160fa40d648118a36552224ccf8f0caa3e342cf8171020e191c7c484d70a1e39cc2f3849929021cf42b58e3d17ca175429180132b62231a24ccf8f0caa3e340a485bd0b3e1264773473d8232076c94145e7835e3aa2287c59f0aee4102080cf131856196c06881008623120474d41019dce04447898f8f0bf604046f68b9901223c52080cee71f1e17ec78981491b760404287853b06162e5400a863a861707c40f793f506160c44991450f9e263b9c7c784ef0c8e17ec87f85210a1e27144fe8f890a6238f2287c11102da03b471e96111f12168ca86800f2bf904067c7816d0c8e36ec2cb82c10a1e4b6c40d88231c7a0234413888b033a18fc3208521085e455c7c1830b06224c8c080446d8ad6165c7c685751f0a11b49fe8eaf1f1e196c2de9481087a3b9c6f685d38bf6024482c446d835e11b4244c6c31d5d11b66158f1329023b9c0e48f8e88c7034477341618b3e1a1a068c0d1028b192c7c740d180fa11b461580d1148e1d9c0a28e73289e23f481d8489185603442368a4700fa0514739944f18ea297c7be88fd1712081c20680f12042290c6f6902918ed0346615807d08da05840688f8f028a39cc08c873d289e204447e903b0bba510c757816d08c607a471e91f5091320bc41c88871d5505167c7814502e604ac0b084ef00fa06442368c2b0ece25f4a218eaf0ba604c42d1880f1f1220bc10391f50bce38f429884892c3525f63b38dbb0b2e25f2068cdbb1556120c3b3859701a239cc4bec5d31d5e01e42d785b51f063cb43a740d1832236ec08c881111fa40ec06892ff1876) (ReplayFast.packedGroup 6 0x451c2ed8c1319320f1410786451e35176e59680bf0bb629543c19147041e327c65986431e4e1f0c33ac4550f06451c4738ac115ae3774a7a8a730dea2a2c14d84191a6e502404d82de8bb702fc3c191470bb6191652a86438402071a31ec20f0bcf0f1478d45db965a02fc3c19147041e0f1478d83b9155102fe5968b31017e2dbc24484591f921f648c98ed7142902fe59890db129a400437687610b2e176c5b78c99078a3bbc7d787d90c8e42848c994f11fe61b0c05f83fb1d7237bc4f384748bb72dbc64c83c5243516268d08b4c8b07160c52d45819e5238a477c40d38a8e13a42a78a1301a638422b8c43308522de225cc60515dd12ce4a08ba9155912b619d8012838f071c89e4485940a42ec9318353239110de06e844d2c264f4468f84c129c5071e3ec8437038e5824a3e8b35166e121456c8b8b0a8d1216241941d150612143ce83cf244a2aac6ee835506a62b0c50c855d205e2ccc37a870f0dae513415082de890b239cb044437838e120c21b8415082e2b0c55583a9090a2ceca0e845115060cec5ff8499878a565a242c437082a2aac561841714ea529459a443795b210dc53a841b0522071c24187a707f62cd4050848516761bf49d98ac2890b1214b04443795b2071c2418ed715562cd43ec941d1506383ca3641c794ae2c9cb0487610fb22cd444f9019038e126431787c11636157c8ce9212838f2cdc3ec8a572c122cd444f84b315560ee43ab901907f6083c3b084ad164e1e7421b83430e8e433c09586c320ba0dac8d4886510d2071c3de889115b211cc20b832d14e910de59b87d914ae2cd444f84b315560ee41fd84ad164e12e496a841724ea29d43bf8981051e10dc380847311e2224a25cd60911ce2c6c59a8b370972105c93a833b13023b9225cc5590ee22aac3ab8ad9083610b41a3922511ba2a449b2871709ea34da259c419082a29d48bd8ad8895b52540d48193164e295c59b96090ec21f64256889f07f6105420b87a907ce2aac4738b1b12c22bac27c936511ae35b456144ad964e126431788eb0abe2c6a24ccb27070e18bca428b1a891310548fb448591ce0de4909446d882a52a437a94ff2a0a459c4d24463a40e4a2c3c19350888b1d8c2da922687c31db42a9430baa5a1e92176c48314ad050e08b814302c50b0639d8ca0857b4ddc099424d867e004a101c267073238920eccae9159e065452641918c7a50ec5988633160d0076186821b2391004e0098f13006200720a2c191295d004e0188c2b0026051452b419da6964ad2068c82d040d01f65b682c080630024789803108c501e6736864480633e3c0048f130026495a007c39902da4ae2004cf8f001249cc7c64009833a3abc0d780130b3e003c77381db1c7a00240c38e73122a206c40f912b100e00c46f683e11022536a018c1af0026023c075947f0a4212b43ea40098026003c0048ee6801f0674757859f035e067475781110082206c40780132baa4abc7394009abaa07747c181db1c7a0674757859f0b8e0024739810d020e1114045952b17c63d4418982ed137100260428081002608540048ee700620e9c03e8f12801301e40a280d103b2146c7c28039040638f40768009006205e40078261035e004c241830f0b2e136ca418f8d0b663aba101c00f00263de2068c1d90a1600c41d381af1bda0244068846d1e2605e438f819f0ff61fdc40e882518c207ac7578f8f0222454c30b819a81a30214040801301a238f46f681d90a16003c04080131d1214847a941d98026592a068c2151e2501e62368f12801f003c040808900261542007cf8900620e9c007819d00f2344c7734079833a3c4c01881790a160e9c13080d1028a067478981af033e37b40ec80791f090766024803909aa0c3a068c19d1e2603b471e81eb18c1003e2858f89006206bc6dd8eaf02de11b478980d11dce04447c7864b0b4654340cf89c5001e37b4afe8521061500c67b78289006201e414080890102004c2a8851d0ce901e60098d9a80633e3c7b7846d1e2637b407882811e7a00dc0408089010a39947a8804705123e4413081af00260ac47c6807909ba3e144d38e7300623b9c08790890c96300482f40318026269c7398031010a02240d781e7295e3aba03cc1af04c23dbc1448081011202147328f51008e0a0479e803708da3c4c6f680f1006201e4325830e80f33c4c009806902da05ec0b98eaf1f1a39cc03c81eb022e269c7c78ee727ba278c71e8f850b2e3e24b1c84850a461ffc25c403188da3c4c6f680f105023cf401b8081011202147328f510432011c1448f9104c206bc0098f83040638f4018824d1d5e07947c78ee701220ac47c68499091205cc73989a71f0a12143fd87f710762094a0c835d1ff215ac15e81d88933137426c8f851f1214c424085b328f112261018e3d01e23d4402380130fc222f43fa850b086209447b99638856305ec26f864d061d09360d7808101120214732828905023cf47a8846d1e2637b47c180f11f2205b41ce824d1f1a49ec40f81550b3e3e3a126c16d1f0637b407882891f22020404480851cca3d44140826100260934a578e72849b3cf401b80470026269c7c284dd21c61fac40f883914664c5c773944f056100c67c1846d1e2637b407882811e7a00dc0408089010a39947a88219008e0a247c88261035e004c0188eaf02da)))) (q (q (ReplayFast.packedGroup 6 0x15a43a740d98e2a006c379879f0a021b74967801b0e2a2e4429e879f01b20b1425f45ab983633249128c66858b1bcc2808767058a3fca06cc0d91d96006a06cc7150a02036429b84ab15062b1c5628ac906521a7485588ed0e4512fe563847f95062adc56492251539036638a801b0de61e7c28086dd22921f4423f8783290a03640f585310b8a4b142de8f01245e08747f744b388022ada169d57b0b922cda00dc4b3064a1c5425f90c5283a0b4c01687b50b5644bc5a2928f003516ae25f87150d56431225fc2d3005a0c945a28ced1a2a45f456e42d3805a0c94169941d168a2b1c5a38add0b362c7a259c02d168d0b4e0168b47064a00b456e802d064a1c543cf84b3097e16ac28082d28b57184c2e744bf958e12fc5118a1f0b5512fe30684be8b5727645a244bf966a14ec57744b3805a2a52169c6ef094e1e3c169851e87a314043be402d87a20ca4016831f0efe1c545f484532a06037425f869f0fb60c6439d853b16b24c1a016c3d1063e1d94016845301ba12fc6e290b118ad00b62b583d1065200b425981af0b563a7c3ed8427016630843f78b368b5715ac1e8832d065200b425981af0c8e14ec3d987eb0fde16ac5d947ef8692100437087530b3636348e78871124a50843508b7e8fd70f44194832d174a16ae2d58a988f6710a460f860d182d0f4601684b308021b8418283d1084e10a434f87b3184e2a4c61147b3a8521dac34f8ac90e5b0c9c56243d1896600b418284010f6a1cb449f900108ee07e41e8856b251e02cc5f486b518790f46259802d08021cb449f900108ee07e42398935201624f447283050dc21ecc69d83b307a21d943f58c2323ce0d7c3ed47ebaa06507406e94c50e8a00549ee858e87a3306c1e88cc68f670c1420086e10f661c823eac7d515611ece35e86fb21f6309c1e88ce68e5b0c1420086e1284e2a6c3d2872d0f661af437d83d711022394391869b0fd6461c4da47eb98820f446a847b38dc210043d2872d284e1c543cf87b3051a0a4453d93ab0a0226d23eac94f14f51ece1eb870798b62202182c4010dc22f6c3d2872d060a2f4c44045f988024304239872d0bf2223a016c7070faa00b45f487b2805b00b43ea8b4b0fb64af429d835f2caa114c193869f16811f563ea802d09062d2c2599165244a14ec3cf93690f022b2c55994f5143229f41fd86f1240a0904a49849f13f60a747a447d5962a566c51c872fa2ca2d2a143c287067d19163b390110e9d00b638a90c5005a1f6a23fc04b00a25614648402d959611fca0e8715218a12cc3da89bf005a16ac621855d1aad16ae3788715218a1e0c3cf85dd0abe3d3c3b2853b2bba4e249a884c1053a1912016c7d507fa2d04a93872f0a7600b492f8c8888ff1c54862941d09660c9423f454d89f23f7223fd17f06761ed46af84210fb64a3c3ea867b0a9a1a747bd85ab08fe3d9a3eac7eb0faa31643978c428fd733a43978ccc8fab457450c8d8f11022174822477d8dee1b723aac71508a6401a259c4b30e0f191ca4d46b98efa0ca44a0870720f61adc5a94687851e1b94194885d0d461a1a33fc6a315b512ce192867f0dc212cc56d86b908a6540c3b5832715bd1ae635c87db2292120a35cc3250966470c1af44b3864a19fc37084b30ece1ed43c091e726f61f6c94786b90e5e2a6455b8adf0e02485a35cc6e1185a32c44cf8cfd0e020ca43b983b327421a6c64e467f864a2b82259c32515c20c942598adb0f021a7c9bd84270cfe1ae434f8427153e1b5e99586a5127512ce19284b28d732ac449b8c308cff32dc6319517182912ce55b8adf0d3a2a7c51f8ba887630ec41d643cd8c2e34121dfc6ef17350c9e37d869d122619fa192c45128ce4e643b587470e2a1a7c5c881af079a1d543ed86470dae42d48fd830721ba26d41fd8753284e24f449d893f11e6237c8008763249e171c19291810d722a644e49544864b493c1d98db1086212cc1948325064e11d41df84df131a262418747639582183455c46d788a2519c3ed8755079a0f3c4d88425219a14ec36b4755879a114438a869f17222cbc3cc8ab3165e2b2c5918b41169638045a3472b8c2e324a34bd57b1bfd0f3622894670fb61a5c35c83cc8da304548df46b98cb2519a34bc71517221ae434b80151656183457743cd88a2519c3ed86b90d2e53fc34f83cf0a82443c36883cd07f61b5e541923f136a1b5ca13893d127e23948008bc11b622b1a368c45128ce1f6c5ae86b90e2a1b44a6393990e8a1d1c39d83070b16163c09e853f223a08fc15482268daf37643068bac8da34e643a2873b08a21a7c38a8b91205657fa35cc45128ce1aae29d87da8d2f1144a33869f16961a5c29e87db22ca443c9d64697965e1e6422894ff14fa1a7c5a08acb15e613e4375874b03f6421ca6b87188d0f379456d44cd9d6e133233ac6e10e5119162a088768bb713f420081950f7a10b449a89272afe220c3958baa8ba316f4640855f0ba2472a05fc0bf1655159e78e8ef1036e3eba05fc0bf0ace176c3c291df21421b0c2de84ab14aa2cc45968b290876427a2edc0bf21421b0c86845678f06451a10fc6c32b9616fa05fc0bf043e2c9c4738783041e157c3b0879d14aa2cb4100838728521c542b38c130ce9159e5968a5515520f143ab83b903fa4d442b384ab098e326c594421f843e02fe2af80bf0f06) (q (ReplayFast.packedGroup 6 0x8147dc815706763ddc5d6861704450816051801b0e2a1bcc0148ff30e761d9c19e8204855b1f4484d40a380360b1405183fb055a1f4422d42ad801200a416280a3168a0ecc19d8317055a0c8c34f8451064e0ffc53c4327968a33fc68485cd079a3db41e58f8a8647002401482c5168a0ecc156832308a20c9c1decf2b15b90c9e5d88bd72982300a191c009003600a4162833b062e0ab45a283b306462a541e5959686472c7c54a81c70b9a10c47bf42c580362a3c87c82c4814700a419180a30d3e114456e40a38052002459580a315dd0c8e0048429055a00a45a28d5b0766494218bc2ad0052002438a879f22925214a0e87831722109c5a283b30c1e0c8c6ad831724a10c8e00d91490052183ca4284270e2a2e44a0e82ad00121e7c6178d0517ae33d467d828f0f3213e4375876111ce157c482848515b50c5e1d98f2b07fa2ec45f38bbd2982300c3b38a450abe1212156c02900120ab48f38be917ba2eb4051c4f90f32028a156c01b063e00a43e882c505590b4e5a28c3f06422f5c1ef8be6858b114c06e8d311b890ab65ee8bff0c0a2eb2143c32114f1088e74b8c4881472cf45418a79232e1d2a014c01b01464524a0e9485084e1c545c8802900122a0c14395272176498c12282230d3624cc473860f14dd0a861948a82850f0a1c54142138fa2071a0fbca71164253d456a40a3803607dc8f387d10052084c07e879f003600a40fb91e70fa2084c3768715020e1e048e2875f26a607bc05183bd0d3d08965148f8b0c963c3a109c55122523b7a0fbc02900361c540fb845301ba2a3c87c930e83ef00a415681f70d9a006c3e88483002a00a438a879f18be47142968e8d08a21f0410987a72a9621ba109cff3044a2e0a0fbc01b00520ab43e8801500121c5410994290e761bb40fb82a1222a2e6a150c483172610c454142138e2a00a4004879f084e114416286dd051a2a0c1508212858b1bb400d42ad802a006c3d180090e2a1f3422d842708a20fec1568483275a470c1498a1904250ab63238c5f16ad0a1e8e182870543470ca7a855d14ed0a1e1498213a38e2cb20fbd02b11a5055e29c850108a603746788461042607cc0fb85d71e7500a600d80d90e76415c3c186f30a7a14043cf87ab0f8200a418b8ead0682175c746402980361c5437980d90f061e0439d80290f561f04541850101ba4034aab84a28053002400d853d00520364171833b0f06005439d905707660ca421880130f823da47c08f7f09064cfc3268f0c81b3002401487730e2a006c379879f0a021b7419e90732852540c3e8842702ae0ecca7a8a8301b21a1c1fd892b28fa47c45694157a852109c00d95030e2a0cf4014879f0012055c54142258ece382a0abc6f30a021b7406c83fb28fa29a41ef94c281b31574194870107660a3450c847315b6224c42e88e505e2091491b8722805329ec06c95032852109c38a802900122cfc0ab86e522a222041918a9681b300a43c08b3e805300a453d83ff02ad00a600d87150a7a1bcc3cf85010dba47bc33d8009005208945d9941d01ba036480642258cf60b8c194843104960cec64b896708a23d32014c02902af006c38a86f30a0214ec59b800915be0cb45c88a3d08a22c8419d8a97165a10c430b8f8080531b9438a801b0de61e7c28086dd0df60a34004832d0e0e43ea004cac90012114ca818781158e1dac01486e50e590366815851e80531e7c38a8009283a114ca818781158e005400d8a8f00521dac06e8bcd064e1b8c5e195852056122a014c0dd05364d3437a8d37063a1424811822508325022004cac7003600a43e880090e2a11fc5c8828680531c543e6845108fe002600d8ac7005202cc8a483330906005419d8a670cb60cb4004402980361f440e3802915721814560402980360a843b380290de6036495591ad1fe61d9c379837d0ce5036600d82a101b2055c3b380290e2a1bcc3cf85010dba14f415691ef058a105428f93152056531c9dd8e1f028202147f742c580361bcc99282a0855b006c76b82a182ae00a406c83c5158e005455e8ac515062a7455f8ac90d3a0ca42e583b91ed63eac1dd907682af2b1c0ab801b0de64dfc06c8287802a08961e2848315822a7455f8ac90c2e173474e415780361bcc38a879f0a021b7429e8ed72c5500a606c871500361bcc3cf85010dba1a7c3c0936908a200a494e8157044a0ab404c8f04844b1d843cf82a1053a41745b1821d802a2b1a0abc01b0e2a14f434f82870f0200a494e947523ce1f44228936901b21bcc3cf85010dba582410e829d04ae055c1698cf90b56332a0abc6f30a021b7414e8257078a2b1cb0485eb02ae08941948f6b0e56326212bc241083227ea112cc1d0c2e307a0abcac70de6140436e829d0bd614f47c58157010a286c7d48471042a3cba0abcf8b021612f433d86f30a021b7429e81af04ae022c7af816902ae3b1c0a7882110960ca4959421d80361a7c22891e70fa2582406c85eb0052109c38a86f30f3e140436e828d0a1606bc290833b055a026410e8c2519c233545e78d5306424afa10ed6090bd608745d28b5517922f2c19492be843b58242f5832d043a3a5460e92bf183d0876372832d2c1217ac3808bc1121e2434428885722064ba4a7b8deb07fe0b4c67c402980361e0406c87150de61e7c28086dd00520874112878f0ebe) (ReplayFast.packedGroup 6 0xb3652d91e714b2029452f8a550c56293c38a8a5d14921d4c5f0859b0c1a290c2ff8a4a81a7294406980a594b6029437685ea814b02945288a5714ba0ec42e68a5311ce1e0c2e382cd0b7e1b0c86743b187621e042ad8a5887630294528876114ae297416685830f3e1d3c1a1855b14b21a7c2138ed7148e2d7c339869b0a2e09145248773076119ce2ad8a590d3e109c52e8a4716be1c9c495892511ca21f43398a4d0e461b8c194871d15061af4929920d149519ce52b80a514a20f145af85831516294c00a8a550c2e3ea22adc0a514a2295c52e85830d3a19cc49588e517f629345458a531b0e3b5c52a85591496291c3cc855a8ce71c9c1d98a488c8b493c52445eba6fe17ac528458394ba290c2c186139d26292a2c1c2cd14ba0f3c2c18a470ece1d749c69031150629242ae8a588b070cb437282cd14ba1e7c3ab84090ebe1bb45248be11ada29644488911206236c47c9835706b22a0c52782a507790b363098a55059a297452a8a830652157c52980150b9a185c7c5833b1b0e3b5c2c1461394aa29743a292531492590c1d9855f14a600542e686050c2e29347d4947d0e720f122ffd0b5149917ae2f580d381a6297a2f5c7b5022a15ac52e8a49040a29642ae964321b217fa069c60b14a9007e00f80d2886f007c21b45cf803e271a14ec01f0539172600f8d1e8357007c0d545c5803e4ed22e1c01f17b116c600f8b628b57007c5124569803e32321fac01f07e9154e00f8e688aa3007caae4543803e26f219ac01f066914fe00f8a268a73007c8494537803e14fa296c01f21cd142600f910a8987007c2614507803e31ea1b7c01f06dd13e600f887a897f007c83444bd803e27da251c01f120d128600f95ee8917007c8304485803e128223fc01f2091118600f902c88b7007c6d74459803e150a21dc01f20210f7600f900887a7007ca1a43cd803e3fb21e5c01f1ee10ef600f8f48870b007c79f4373803e3c021a0c01f1d790cae00f8908864f007c7584323803e39aa18bc01f0b850c2600f9054805f007c017408b803e022a169d44715950b1659083b3157d09365228b270c163512101c5010e2a1e7c8c3878f05a21ce476041a5853651ec9a6850907b904762e68f8a81834efca13407593864142039c6fd023901c67ea90791fa501be3b0855280a3537c9f5860b1931013e200875306523492026cf6502de080a025c2e7002500863dc890d0655007e038806f009e266c00f820b042a012c010804d0fa21e4a026c04f227a266a00fc01f0097013c44f899a803f007c010896f07f6013c4cd807100de01cc03a896b0096257420c896307521e4c028936908a6261c4c88a82809725ac00f802112de01448a8888110ba012c9b48453130e3794541404b803e1e4c010c051009e266c038806f00e601d4228844d082e10544ce8a8312ba258ca9a8992803f0144010801f204e01344ac804b0af90146028807100de008400f81a5041606b49b3405180a225640d2807100de0854126899d0182263a126c04f13364da4547898713262a0c4b5855d131d06960288b5d12b10306037807500e201cc027899b10f2258c4b594a5215a2572028c04b009a06bc18482d313d9013e038806f0042007c025804d00e60b144ce898f009e2564028820b08764b0c4a287e32656259406089ed034a53fc4ae8341065a00f2060c2c5009e11640279167131e0144162899d009e256421d92c3128a1f8c995896500de01c4105804b009a01cca82895d06820cb470b4051809e2564162899d0c6a25fa027c2c5131e1e8c0278a830fa60932027c32303260c5c4b7897f131e0b144ce807100de01440278021009601cc38c844d12e20c4c30384fd0682260c30580c129fe25e44bd813f1f490c5e18b896a864725ac162899d131e012c02694d1086a25144a687e320024cac4b2831712de5414347895d054207bc20681f908ed0c5e4c782c5133a53444a287e32656259443e894911ca1bf4370806f003e2e142008a9b12ba43ec4bc828d0de2253c1208ffd0d3602ec826834a861301c4037820a85a706bc8b342c5931e264c9b48987058a2a0c2ae896a858b264c3a99369130e1a74ad3895d0df6013c0258717053655c418e831f089e3b64200896e849b01bc03982e306520932156c709170908163e891e683fb07f4a6c81bd03623bba0cbc197040a0f4c0c2926327ce1e143888d8509e642ec13e808b0a7a00649ac85b10eca141c284874f26a21914017835714090816931855f27ce1d2439f90bb0e22471428086ef0a6e1b74184914c832f498c85d827d0f0a1c446c285e50a7d055e1d983a91561028e2e686170ab20eb46e18a0e8053006c01480a30a021bcc38a853d0f3e58b2014c2050146006c37985010052002438a916f02ae2e4420a8d791aa617ac1e28e2b1dda2cac2fd8fa882af00a45a28009076608141fd877302ae5214a0e8427187e0b4c2398891111e237c43e91f122ba33ea0abc01b014614f40148009032e540c3c08156832f17ac6a98b45032e0ecc19d82d31ed64cfc11242058146006ca3e871500522d140048205283a2e4416983bd14f10816051801b055a51f438a85010f3e1bcc36e8029168a00246a985eb040a1a7c3c0845308a20cec98a82d3076615a47b583c506e623041c242058036028ca3e82ad0bd600a46a98b45032e))) (q (ReplayFast.packedGroup 6 0x3f947f08f6d1a7229fa25cc56b003e0f0a252d1df23ba041c10544999b0e21342c487d122e90ef653283b914f50ec691386c323010b5e4e485b5230107ee2b183590e9d07b60ab8ac902ae0ee454e40d7a3d22bd200fc3eb0062007c68b80d708a212945a481fb06520cec4268a7f159a2ad41d4840905ad035e801801f803e2cac5a4845124221bb420a841726fe071c4b084b8803f105420b83fb0ec2007c228844d156a29fc56681fb07521bb45a68d6d23a9007e90880d703da007c1969613054a105420b83fb159a1624108cab50ec21e743ab8be10dda399c2538b431ada2bd41de891113562c1a0f6c0d7082a07ec147841705420cec37281ed078a1c041088ac1153a2b2455d8799077213f46d58720842310c40ab8f6883db00a41e28cad2b2e2b3206bc415082e299453f8a670752007c0fd833b0542126200fc4170ec2154c01492110e2e2a3cb099019003e162a018c3eb109a227c1fd84170bd61824226803114e6299453385fd086a1de4a68831f128e421c4398a6d229e18c427e82450626030c1084031909a17ac3049613089a154c20b832d01ae4f5c0188fdb027e191487c40d7909a1824b09844d0aa6533c3a392110f6a1f643b0879d23be19142c589c91e1607b406b83b08c1317ac20b884d03f60fec15085fd0c122a74a488ab08c131ed4a9a85888bfb1bf4532932714cd17ae4268b2b082e29e45578797158e10d41d485eb152a11341e28dbf1dd617f42fd88e9128e281c5a245eb8ef23c7a1f5cb11215a17ac8b783eb161517ae58b94e918b90fae30485ea86830fac1a047198e32181456b471995b21c649f893da874710cc0a690b30e6e0e8a36bc6d71276548456d46098c0a18245864719a27a1ba2383c5970b9a080479892271d451bae7eb8ecf0b3e3f62374d3f115c11b3ea5d9227192a4862366d41d0abe17743c186b3a33a521a355cd1119720ecc6808b7b18f20f143ab8dc320d512b619684ac8d2f2ac47fb8ade828f27240a3468fac121a5c6fc468792a242f459f4645a3be17ba309c613053a0ef2309c71125390b7e73f8fb8815302a416f45eb8bd62b9432286128ce7105c9904613962e184c8b78b0c8c272a9458986130efe0ca455e91bf08621a94488875f193a1a6c391461396262a94379879d0e2e184c230934d1a6e1da45698af7161613d430c8673063e2af437f8717077210a4343889111724e1c29480a50186114c92c46878eae237c3528c07161d19ce1dc8abd085211cc448875f1ad9184e5898aa50de629bc61986e5065a1d7c3098ad31502140457b8f93122235b455e46139626184c537464595ca3b5c5378b130de646bc5698613a9ea2af22ffc6d50f86414a2f5cae51daa1bcc8d790ad18b904a607e81288b7f1144a7f40218dfa00822d6c401151916662168a848b07083c1e28f188ab72eb4256449fa9fe5632236c6e10ea6247c25888ef20f6326c3f189112afe11ac69d435f868e10bc1fe95870b3108163b394ff0666114423641978bba065c58b8b130b8e127c5698205161e0d7c8c58abd0fa2528458a435f96220d7c1949225154a145c58a87d1066612b228bc6fb08023b62102c205162a528455e449f8bba2c4c0cb8b1716221e0c2e3948d06be127c34d869d161e081434f8691162a16b455e8c13154a109c36b449f96222c4c55e91bf076608143938b1523fe24aa0cbc5dd1626171c3b68f030a2e3b5424f89231fbe423485e8b0f0e12065c57b449f8eda3f9c4f0849f1549145e2ee8f0316261db42e3869b0ab642344a4894711ca237c7f38aa516221ccc28b455b8e061c24587926315ed145e4a78a6e893f53a458a415582da44b40aa4197898e065a1aac6d50d9e03f44a142ad830a141a11eca5b00de297c15689351fbe02941aa8a6080df296c0528a61047a291c0378c11148501be52e889f014a29843b6823d148e105c525908119de01bc528423d847a3b5c521423d847a29340528a6114b626b4a748a4a86ab5344524423d814a547411e42ad8a2e0ab4521840d06aa478a156c2ad217e291c9958a5a855b029453087a3149642048109403055a290c24f8a470eb64d8c1a391790d650ab677d8a57014a2984156853b149d127e7fe963e8763127c01740a5859a029452f840d1c32408485f8a4286ab1d4c52e42cd859a290c52d8a5d0c2629240528a5f059a290c3748a5b065a2974a13893d11ca34ec52c8781127e40046d8925315050b361aa90bf14ba291c0528a5f0eb6034c3da83b11276237c16681152af61912166c0a514be291c3ad83b1059a0d1452443b1814a297cabf8a5a859b294452383b9014a297c3ad893b10d2237c1b48229059a1a6c5db435594960ec4541855b06aa29740528a5f148e1d6c525855b1492590c21487730b3652846c68a530b8e21c42af85bf029249a22adc0a514be1e0c8a2435594ba1e7c3b383550e9e29540528a5f0c1629442af914286ab295438b80a514be1e7c1aa83532ba60c8c88343b19496029452f895312ae29744ec8a48859b508452440d394b6029452f8a5d059a294c06991e714b2005434e8fd51fb2173452b83b10a76145eae98a548763294c52c8a4f267a435a166d1e714b2029452f918b14b62a0c3708a4923ca2972069c2cd14a6452452780d314ae186452a40d3a2921e0c069855f23ce43442ee86c31e8d) (q (ReplayFast.packedGroup 6 0x140c534841514ca35b453345038dda3b5c8518a9f1ada2ada243c415207e007a23ec193003d0c0e53982a316610086581847d160e008423e95e3160a2c1c76b8303154511f6af18b0522de2bf43028afa88bf185c57d434b81864caa181c76d05460a2c536894710d2237c89c869b0ebe42dc114847d21462b4217ec211227900860108a6c818724d43f18fdf01850a2e061887d29a20a8c533828b156e0bf454185ad12322b2c76b8a9c85fb1bf4a68828b156e10bc8468d1920e20bf455d84f906950bf6a68828b156e10bc181428b8546534453380c30fc642bc17e8a8305162aec8f5823d089a2b04a7f925b09fa18c454e87310c024cac0c994f115950a2e17e8a8329a20a8c53380c30fc61bf41459071084e4dc4a7f9613153a16ac995909685170bf454194d105161bf427c84868187030c54182fda122547a061d4d105fa0a2c1518a67053e243c45b86fd08be1dd456280c3090f08f4a658ac081871bf422684f915822aec27e86310a4a14a425580c3273e34a434d8c3688bf1e8437e908d0f6e109c9b89613158218c455d934d210e16ac18f96550e410bf617e845e8607432c56042fd85fa2164a6886fd1c3a0c0ca65823d0d0e2adc85d84f9048a4114541445fa9a20c0c22f94d10c622aea22fce1d25850d2e11e94cb0607534456042fda9a20a2a15cc43515910a8e01086fd05462524a688ac885472394879428b957e55345604255838e2ce2010c6e5065a1db414580210cee10d421c825515050a2e151949105161a6c3b686e5065a1bf4844822905fa3874846894910a60ae41488ab685fb0a2c34e869b0eda0cb415782a329222b14a749089232a07b49ec91771242109c9b88a830d6255b47d142a387f6227c145c69d0d360cb415787b50fa612b40098fdb05460a2c21a83b30ae60bcc7cf83fb081a44fc22682fd06062d04515823d18de55b49ee950e85470abcb2094911c3a112c565428b865a1ed43e98013055e0a8c145913f084a43ac0f68f988547109c565840d08950a2e15787b50fa612b4152869d0d361b9437e8ff5297a0fec5658ac508960a2c5179371127a584c0d188e515820a8c84c425588be2b2c55b86e5065a1db433b84272b161b94196876d0696244446f9139153908463e88d77022a56f4a748b4d156a0ee43ab87611692361c53f832d0dca102444f86ed159a35b43b98891090e11cc6d8842708662a0c11e82a50e26007cb0983e704220954a2f94dd2691121e5a68b492b3a2d0c23cc6fb27411066956822e866715dc09142b59bc2377c0dc8de283ef2c7c052c0a51a662b545918401090e17f455f40a5814a2c7c6998b25157e44c415a81f6814b34cc5928b1f16362afc0fb80a506662c6c58f8d33164a2afc0fb80a521ca44c400a84190e56144c160441996362c7c6998b25157e07dc05291310ba243943b080150f3e3b5c889851323461632199c79f269a174212bcb1f04ae2c6c1998b250bd6182432288e514e21b946064333963e095c58d870d066629c487988e5164211e4899433385c6029212bcb1f05c6095c59287d106522c84009833b06662a9c91287b115a9095e58f8b21065210e44a8894d113e40041fd8d91157d081638a90b4814b2a0c3da8b21058a02945538419040a095c573947d2261095e54187b5058a0294553820515aa10ac3718257163a19742a68b18814b1ed416283290e0248941dc8ad5082e2afc2ae8431163a1c3c30986a5210623944488bf9271e2b9c05285030b91121e49a932b15362a9c58484870a5629c2243c93515362c24370884f065a0a4415c8229090d17f6805915114e20b14590452b8482121e3c785fd15cd0b165918b250ea614ac49d887311be121c56a8abf058a50841a484290ee6301c34d839f27522c72243cb230a5624ec46f8753157e0b146038b1d217e1e0455389370efe1c9c8474479964224f455f84790efe190c5388487164614ae37086f9284d121e3cf84790efe1c3c55f864314e24ebc1d9877310ea1e043968ad508520d241cf82450d3214ac243472d8d5e1184395c5d11635190e495893d0e1e1e041578a2f03ee2c8c9c68aa71c12364a23ccabf0766224c3c082e3065210c46d8847907f6184c53884ad03ee28dc2048b23154e1f446098643295a02942e4c45107e61722309c329112636c449e861316461be6200932b15aa42fc553461391260ca437c8db084af1c3c3c0879f15060ca438083cf244a0a4c6d18aa71646106437a8abf058a44c412b8773069252fca3e82452926481434c861323a11c9e35787da8e47065454346af8e462c8c3578a7116421f44227938d0f922a9c58e8cdd157d1c8e3578a71065a1b945908a2f0ea624f44728d3b163a1c8c592878126f608f455f82c513d11c8e2069491157d1abe59090ad16461abc5928645154e102c2258435157d1abe3a9844f29fe2a9c99583b91276237c6038b1d0f024dec11e86af157d191685f8d328bfb183458c45eb954e17f42f58b228bfb17f49de89448c1325242fed4d1157d17ae2f585d18ba22b9a2f5c7b50c8e2c64301915b161117463028b188b1317444e494868aa71fcc49191f089731e6427e8902894b22342cc449988520ea483743cb8c5e50521d8c3b11ffd01be25c856b003e01bc2b5801f09321bb49bf864507960fec6c3884d1cde129465481f903da) (ReplayFast.packedGroup 6 0x3734024801700c213643f6406781ea36b413c850680c3197c32e85970b66373426c84b680b7197c24b89af09a6373432a85b32241005e00b8da502da367c0b98d9d022e05e46de817b1b9e01a40b48d950cbe19749ee814313c6165c2b585851b9a50ac6e5401780d2019c32f80170202367c0b5816f1b3a36f4a4082970ad6210445182ec802f0184034865f1b42005c6de817d02ea05bc6e78d9d1b3e1b0c9ee8dd1035e077c2cb85b31b323734029c5230339005e6d082eb1b3a0f140b58d9f02ee373c087806100b6014c0338d950cc2197c1ae8767088a06bc0f081df1b92366404987df002e200c41f960f289608bc1718da91eea369a175c0691b2a197c32e82ef114e0bac6cf93dd1392165c3b38375096e4f8c6e642eb80b6014c034806702d2198432f81710222373c17882eb106e21043ee88a3012602446cc8d9701f251bc28584951b9616142758cbb1742022a178d45b1ba90bbe03480670cbe20e444282eb139238c46cf856b05db05c424b8dcf0b0a372a175c66106ba0e0412a42978cc232bc47e835d04ab08bc6d3424d9f3a074c71f41c79e562d12090c24115b204845418255060a2cd2090c2ef052e1d9c1208ad904aa071c1268a75175e048449a8d5923c635143a9855f2382162c162c4a72bb109360e38b35052e09541788121126a55fc3ac82c482430bac177941d05da1e0c3cf8297038e0954805812104990bc61208a4104a90bbe12a8b1b0482169456c42ed84824b52175c2410e850b167618d44852f090456c829715062aac1a382550eb6071c5ea8b350dc210ac18542978482071c5ea8aab15b22cd412a8297058a560449a900b085a4b4c93c429784aa2aac3ad8241038e2f5456c829716750b1652b941d05d90a5e94d8ac284832b0c59a81c704aa2cdc3a987db0766090453a90bf155624dc995834b150624ec59d88df089e301c3e48b3284830ecc12a8753166a0a8c5f08bb51676265c5994135a8fa406439c40a9a7ae477c3ec40738dfe1d4c3708073048204d44d8957f127a22ec472871d0e421a6c34e82a1015234b453b41358dfe1d4c0108d2d14d60a5c34d869d14ee1c3c3489247230e47445378607137e04d214bc7531a5a1b8438e891111be508453342419a5a29fa039c6ff0ea61b840108073052e15bc120871c852f15bc37f87530dc21c74488890f121a1f8c45a957f07f6237c3a9942108021d7425994ff29561144541922b047901ce37f87530dc201cc14b871d1222243c46f87e328424cac54e42978d3a1a6c37f8297058a1dfc54e932b127a22ec0548ac4858b1bfc3a983291a4a102c54e42978d360a5c54189371542461c3058aa4852f1a6c37f8753052e02a445b87e31b1a55fc9958a9f07f60f7455042978d3a1a6c3d18aed230e57da054c4fd0f021a4425585250c664dec11e4073956a102cac180a90ad900860108297009e01cc17582c50c2a2c5a175c6ff0dc6183459687530eda0d2c18191d9155242fc56b4073969e2cbc37186ff16961db4318807324b62524472894710e613dc45d852509561c7434e8b410e3a1a6c151832914fa2a0c565894f0d2a10d44cc8ab2858b013c5a6875300421bfc37180a90d8e090648888df28422b32054cb4d0ea634b453f869b0eca1bc44a78ab52656102c49d8d6d1599013e285804f052e5762027c32f0ad60a5c010804f01522d2c3b782ef095612c45918197224d02a605481af00420a5c197804f0ad609041628b210f06065c2af86b2858b13dc37f86390ef612c438285250d362b2445c88b508660534439890d24d6422c3ea42418f6a1bfc371869d0ede1d4c17786c7095612c448888df13c2171c6969127058a29c2054c23d00420a5c197804f0cf6191c2b580a915061cbc371865d233224349fd88b5121e1f8c48888df20f60ca411e87b509ee1bfc3ca8b8726560f1c120869d0ede1d4c743891f0d0218349d089e1095e0bac0be85290baa190442188c684832b7c53d85bf156102a60108297065e013c27b850b26f650743b5824103ee12c417780a916950bbe371869d1d0e23b43634241a83a1abc0548b4b12be2cba054c46d1369013e02780a91682183459440a98f021c3c34f9253067a109c541823d018e13dc37f83292332243442b88b505de474c293404f8c8e15ac27b86e30dd2013c3bf871701521e049bd86cd047a07dc31c86db10ea230c46c893d07960bc4200824085e32d2c1d18aca84833fac59640a9967e2d045628753080210a41a48d8d239e282c3f7404f8dfe02a459f804f168102a63cf87810e1e1a7c213832905261e6c27b86ff0dc626ac351890f121a220445883c710ae1cd417883fb1422590412286f1240a090434c848f090227ec288829d0151111e3da8e2c865f0a5c285830685fb50743bf4299854629ea14bc89f0ebe142c2a383fb0042140c17e864709ee1bfc37182a3051629ec4a486f51dae428c45988bb11ca2ac456f919913564b5c197833105320a5c2a68b3f0eea218c05587f7165a20043188447019214a22a6c42f0516251c439867b21222b24ac7926b10163a2c127816d0a572124103450387f6008437f86e30a060f3c17e828b000a25244a388e510d226ac38e832f06621a844b4852b1dae2a743b6875707720d1c6298cef1fee3b241b5452b85460eba281c2fd07f60a8c14589470dda))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c080011b96005c32e928b0b2e004445388c90c4e37342d98dcf09b615e42ea86472281004600381011b42043c0008dcb0072198432f888502f6373c2d98dcd009213543ef8495012602442858d99139e365a003cdd1000e192c6d24007800e014c6d081e71b9237440238d9d27ba01842cb80111b99011e00380531b4237440f28d990002372c0238dcf09b6369400b816f110a20bc4d440538002372c0238dcf09b636940298d9d0af205bc999945280a700046e580471b9e136c003865f0cba4f742cb80531b3207ac6e480611b9a44344538885024901869ee8da500c203d46d684e3026d01869ee85970002372c0238dcf09b6001c6d28d95033a1d9c9f1837508ce36f2029d3dd0b2e37440008dcb008e373c26d8007035e369401c80171b2a198432f804301da06741ae876700a637342dc85b727c60dec1ba8da71b7a09b420c40479ba2061402394711b4236949ee8d9d02c6042c0158007035e00046e5801700c23734ac884e50a420e6c6cc81eb01ba37241f9907d0199018600b857b0579011e00381af1b4a00046e5865f0cba165c2d98dd11b9a135488688a7112e221440288e3092a142c0088da1003236641ad85210a9200ee3298dd4803303b479c40118002372c26a865d221a225c4718007035e36940f281e71b3237242918078800f369400380191b9d001e00386c31b3a00046e5801709b615e40b788851146232440b85d528a6165c84e8da0800f001c6e7864d1ba1001e3618d9d0c8e00046e58017030a13bc3fc92270b66042c6e683ab057900060038dad09d200046e780111b4a3cec08082611b4200ec0d781e103be37246cc82e901de024c0648805112e20ec42380471b5209ec13b827d1b7a369c6e9817700c24f746ce403b8caa13a49108f3a802300046e7801100334d046d082511ba10046008864b1ba100460008dcf002252746ce4011835e00446e68049000e36b407a80011b9e061400b8035040e20b445287f5007615ac6e8801902c651c4068802b1b4212a40488d968033061432f865d0b2e018425b84bb1ba601ac29180471b3236a413e80188077005c0d78207105e203c41688a5030a197c32e905f28a6042c6d0816303ca165c6e88d990a4612ea008c0071b5a03d40008dcf030a13a44f185b313f2042c08b81650be615ac6ce81af0c8e417a000c4e9000e36b401d8da5002205fc00081b30306008a128c1b70479088632f865d09ae18420d9cda5011643b407e8da1036636620bfc035006636746cb817f0206022a000c0011ba6137c0038dad04e606bc008803b1b4a03d427482751b9a12046e8864d0442056c04580fd1b32010c1584221802e3a6c6cc8043061d000601d8da5000e36b46ca8221000236a40348dcd04a209d4135829684eb012407a80170cbe19743f088a5096e16746e84251806e0a5a034c481224a198c034400184ca0002110c1af000e36b401d8da501ea005c6ca806b09ae373424091250cc6374432680691b5214ac0234069a7c21a3411090ef0db9011e330865d00d100460038dad0076369400880471ba60a240114069849e0b941738dc903d63662023c26109be00046d4827b004711c46de4001835e03d400b80011b3207ac2348dc88003011c330865d05ce093c3fa88470fc2201400080c88023098404280810076369427480071b5a198432f90ed02be05943618da10046042c2cb8d9d00d200d46de852d1cca374c6d484df008e09440088d9901261f7201dc4e9000e36b400b86610cbe060479d8101020e09846d0803b2516481c36185970046042c6ce803500d236f42968e651ba636a426f804704a2366407780932025094633080e113823732034cd9d004619740348dd30506143c6d38da906c6273417182e701be3662034cd9d1b4205d447c880f255d00ee0808da104c206040038dad0cc219740f081df1b92366407782e92c1e201442388a9049e36a413d84ed1b7a05d46e940078cc219742748109007636f40038da503023cec1e6954104c209fc6e98da91b4e01a46e7817511ee23e43fa883904a205dc1ca8d9d293e3722034c06928c5001e01d8dbd000e4f746ce82eb1b9e0ab4aca826104fe368413a8da685d700ec6de800727ba3674327857705d6369c6e882ef113205d4178c66b1ba50bbe9ee8d9d002e20d440a89a9255e36646d082ed83ca4272175c26d02ee4bb49824007807636f427480691b9e193c00340698212061415683cd2a82098413f8dd31b5201a46d3403b850a00ea003c4e9026e36742cb800705da137c6e983cd02b60baa176c017226d0bae6ce80171b2a198403584d71b9a12048928dd10cc619ac6d3817706c620e4978882f0ad626a47268d611b31001e2e384e9026e36742cb88cf107e22640ba8dd3000e01ac17540079b3a001c03182eb82ee0a5e3358da6826f165c084801702fe15441e6808b2a8236f46e9826104fe36a46d380691b9e015e3c384df00ae05d2003cdcf002e367401a8577226e504446488cd000e203c87183b7026d06ce0d9823c81a3198432f816302ca042c0d787dd01a109d6a11817680d300dc32e806100d237a4456419d835e3fe42b588ca807713a4084803a815f20e4895843d2916365c28580ae82f7136c0b741778cc240ca0bac65d0f0e09d426f86a682df197c2bc849682d3195c6ea40698b66) (ReplayFast.packedGroup 6 0x367c02286610cbe19740238dbd00a636940838187290213b46d08da9022202445ba826280a7010c019800b1b9600046cf8045002e365400780f1044205546e6839900d236a2023c037008600cc0058dcb09d200046cf8045002e06242e284a1079a36940748dad001e08841038dcd015e20ba01bc0430016372c0008d9f002e3654330865d0ad600dc6cb80471b4a003c32780f1006a232c1038dcd00d6137c416882f1ba601a43fa88390cd636a46d38263045e36f41ae8a30808f15ac0058dcb006e365c0238da1008613a40008d9f002e198432e8107030e32bc045835d1ba2098432480531b4e08bc41b88410fea22bc2ea84df1ba617142768dbd04c636a2029c261008600cc0008d9f008a005c141828104fe374c6de8dad01e60312023c043006600046cf80450cc2197c08880910fbe206c0238040806f002c6e5856b008600cc27480011b3e0114330865f0a3631dc6d08111006e36940c3932907a612449468da704c202341578994806f193ca418065258d00d626b8055001900ce0058dcb0002367c01a80370066017402f80591b3a369c6cb93291b4a003c02d8dcf00c215ac3278053000501860058dcb006a367401b8da70066365c02d8dcf0206146c32e898509d200046cf843d17e639543358dcd06124a646e985a11b7a1e1c50e405b820613a40c5858517e6022a024c7850be1011e0e48dd0808700040298d9e8047198432f907e801b197c32e85a1096d002e32f800b001a373c26d8124803b50945b68060801b002c32f84ef003a36940c78655001a0eac24b400d89de00746d2818f020e022c130800d1b3a137426a80431ba6373442285c528d220e46de81771b4d00760008d9f001a3674086800b0cbe003c00e86470af64bd40328496801f00040078d9e803b00346ce84ef0002367c00e81451b7900760068d9d001600046cf865f0af6125c4d78253251213746e683990b2e374c8218da8801b00346e9865f0016137424b856b092a142c0c5929309de17d43298c75060d00360c5800d0cbe002c24b856b002335946ea400d89e6062c330806b09aa37341e68dad001a36940218107108a022ca3488391b4e08bc116835d055e0acc81c8d96801b00046cf800d001f06f46e8400d83160f346d6800d1b324c74011400d83160f346d684f30002367c00784a1254636f40068da8801f198432e81031b2e3e846d482e71012093a005c0390002367c450889b1146212c40088170022369400584d300d6136c26e84d51b9e374c6e6800f1b5a00746ce804701fa040c6cc8d97037228b4a3f82e305ce14841c98da8803b20640008d9f008a198432f810d003a1f740d781b9011a03846cc40478002367c330865d031612849518dbd0fce36a200ec0011b3e5014098835d075214d46de400f801613746e984db1b9e228c40b80011b3e005c1e6818b1a3a3672005c0111b4a226c40c88a1107e228c01c80011b3e002c6e7801d008e36740c5804901d203d4033805b1b5a36a46d081ab001e36f2024c0471b3a00e4451800b1b9e00046cf8045002e01b40248dad04e20994139826b1b7a36a46e98da71c6a0e0495440498002367c0228017114600e403682610016373c0238d9d0316141a023c8a3102e00046cf80171a3900760008d9f008a005c0d881b9037636846cc8dc901f636b407a806d04ca09cc1358da91ba600746d3400b8022369445188170002367c0058d9d021a15e4a47400b8cba00046cf889b114a01846e68039114600446d280471b42206440088a1113220fc0228017009201fc0c48dbd02ea374c02d806d04da099c1388da71b5236b410d868d18a2242c17182ff1b9236640dd8e2700160322030c5a10c4d016e330806301ea03c46d68d97078227bc157822d1b4d012644d80111b4a011c44288c9009215ac0008d9f002e193c2ea80538b3e3742024d2fb1b41011e40c80011b3e27746e840119142212c01c8043002215ac0248dcf0af236740c392fb27d2011c6d04049831e22844258043002215ac27792dc808700046cf865d09b6137426a8dcf1ba637340c781070a1e1714a348da91b7a098c6d340119146205c0008d9f0022048c6ce40119136206401c80011b3e011400b8d950cc2197c0c38011021604643ee8da1012602446cc8d9701f24d3c0d781e302a2053c6e88dc90b460e5c1ce859f1b9a36f46d48dcf04f607fa008c039030e228441f88a3230604fc0218dcf008e36840248d9700a605a400840539136200445180011b3e011400b81af03b607746cc8dc901d628b403682e904c2141c6d6404986ba198407f86652a920abc1188da7047608d40ff8542808f0d7444d8819114220fc0008d9f008a005c6ca86610cbe04443ee8093012236646cb9439269e0abc0d781e30462053c6e48da7072e0e046de40439ba2221446480011b3e005c2cf80070ba900460008d9f008a005c106810501d236b4036827104d636f41c08da6800f191caea40019b2a198432f80011b96001c0088d9d022e4f740238dcd13c616e42db8dcf09b6010c24b88a1107e138c9e78f3b06ba0dec1308254808700446ce81170086001a023c007002236749ee8597022e00046e5865d0c4e229c44289af008715ac8c14011800e04046d080011b9600e4330865f021e00440ef8d990086024c3ee889b02f6373c2bd805a8023)) (q (ReplayFast.packedGroup 6 0x67c8958ef3015a06b472490a700f5015e0138103017614ec03c8e5880ab010c2c28fb50afe3c8c01d8fbd006e3afc7db85a329063bcc08c93c700ae31dc88c80970876015202bc0371d7e3c8c0de816d1be62e6428683d880ab025c0818cdb18ee00bc37b829d1eae27c48f64049831600dc75f8f231bae0504b1191f900563bcc02489c51f6d0126272804923b5010e32d8120806f017c02a805b006e015c0218f231f7a0614035922727ba56540b18e7b1de6042c0b9839b20be392407a81eb1efa3ecc0d5859480b7010c7918fbd0c9615ac01b805b1f76061403084ef0bd901860218f230076016c7dd806b0ad60184033406b806e010c7918fbd035e06dca1e8ef280cf016c7dd803700863c8c103882d104a4f74aca806a80b7010c2e3865b2b3500de7de80431e4600dc7dd864d00ce048201bc0431e46375c036805b01ea03c40768f7d006e37ca036c0770b5e16d40218f231bae05e40b98f991cf6161c08d874e80b7010c7918fbd0c9616cc7db80670b2e01b40c2805a80ef061403395d080db010c7918fbd14ae06dc9a08ef280cf010c32d80431e4600ec32385dd00ce4d040218f2300fa3ef2033c1850b663edc2cb805b00c306140218f231bae05e40b98f99028639ea01dc0f501e203b40308f7d1be6392429d803a80b706bc02b80431e463ef4103882d10662004421863f0bf63bcc0f381e51f66392445580cf09b20ba47df83cd1ef9015e0218f231f7a14840338e7b02e6015c323807700c2017c2d980951f6e06bc02d8523040e392441681e500d9025603b85211f7a16cc7db85231c9245cc8c5819080ef015c021865b008601dc7918fbd287a01f61288ef280ef14847de807703ca39242918fb709c6133c03cd1e70c6d01de0d780570c8e010c79180671cf605cc2908ef3021e0184103905f105a01b6412806b9cf63bcc0878fbd0af617ec7da819b011a02442488df280b706bc0338e7b0a42010c791805b1c92079477980612a8d019e2908fbd022e1b0c02a93fd00be019c24185b300b639240f581e51f66352477985490bf60fd46814067a7fa017c2ee93dc80c3375c07a80f101da3df46f98e4928de4fd428a851d05f5017e021865b00af048402ac0431e46014e3258fbc8087014c02a81931f7a17ec0218fbb00ae39ec36189c903c23ecc6a483e880bb1d9c8e540578bf604ac2bb948716150156945926d1de6010c7dd8fbd035e077c724809327ba3bcc73d810f255e17ec13740438caa060402a804302ba4502021c4ef1e76041c0808ef300aa16d42d981811f7a057c0f085fb2b723ecc7db8f99008612f4aa093d31f7e3d641ca867d19bd01560c08163244e49b477980551be602440858fbd035e077c0f083f31c9203ac02b405b9f7a148429195911f6d015e09081f70c3e185c065405581fe060410a405382023bca023c2af0959010e232801280774a0415780951bae02f415f82cf1e8650cc9fa931b05c60bfc7df96111eb23edc10c931725de45b201bce4928de50e437b8515057e50cc17d93f4806b15a42518e2f269a285a019c4d709b63edc2408fb4804711ec26a8492802f13c429e808a80231bbc3b284a7279640948c3400f8cb20dda006c78321a1002e28d946e80030004011800f1b4a00cc10740018016373c02180011b3e00346ce810d0022191c019800b1b9e010c0068d9d0002367c00b8dd103a607242bb8d991b4200d404e80e11b9900ce0058dcf008600046cf800d1b3a04340d780411036203c19940238002367c0068d9d021a002c6e780430023010440d80011b3e00346ce880f00160ccc6e7400b8016372c27480231b32004401d89d08023008c6cc80fd006e37340088d970002367c0068d9d021a00cc0058dcb09d20114330865f0cba14846e885a30976229c456889d0fbe212c4118091122a3b446d081af03aa36941c88dc9031e0b8c186808b1a4636a2011c0011b3e00cc0068d9d021a00446cb80371b9a37440758523004500de0088d970002367c0068d9d021a00cc0058dcb008a198432f84811ba200dca3c8597008e366404781d32245011e029800b1b9612040088d971ba200dca3c85970002367c07e93110a16011c0d781c9173e3682029c0111b2e374401b80f100ee3692023c00d1b3a00046cf8017122a0f6440d8b9922563694a4486671b41008e0228022806f00046cf800d1b3a043401980450a4214c46cc80eb0047023c0e980228023002c6e584e90a3652dc01b800b1b9600442b581030a3600346ce80011b3e19546d28dd10b4651246e680ed262214c46cc4037802215ac0068d9d0002367c01b86551b4a003c94440378016366c6e540118016372c2548027001612446e5400d8016372c006858503160042006cdcf001a011c6cb400d806e010c0058dcb0002367c28d843d096a31dc6e68da51b42135c03e800c808f00dc0238da700a6011c6d3800b1b9636f402a82f1006e010c00b80570c9e460c6d240558066002c6e580011b3e0114330865f021604643358da11ba60244360817480a70e0471840478016372c274804704d609b46d68dbd02121542023c0470c923742023c0430002367c00b80471ba6137c02b8dbd00a620cc46685d91baa19646d28b991ba1014e019800b1b9613a40008d9f008a005c87191b901d215446d64047806e00cc0058dcb0002) (q (ReplayFast.packedGroup 6 0x28405d81208143024454f864701922abc0358ab505463b845324091a36e01ae5588aaf00d602441098ab30242028405dcaa90c1a14ec55040a180d602441098ab30f6a2a8c0398aa88123024400a80a1154a01ac553879f0c8e17343ed87610176033c06680211542129c068c2c10b1a444c8d140cf8122005410782b71e5d03360048157017b0f147d440bb81222a9c30b8aa8814301ac3da8115017a1f6a035ca9d15622aa4050823d00d62a7c21f834901222a9c0a685590c5e27fa035caaf0f6a01aa050caaf17d2479c54e8a83155a157455840918142024489e8ab281232abc050918b150602445548aa30f6a1b84394806b153d028604887b50142048408a8aa5032e1622050c6470fb62abc050941d15060ca4048802115422a8c37f8aa909fa18643cc86470f6a02ec3018aa515160cec5328db50d1502860488aaf00422a8455486470f061e7c3038ab30c062a943b0855f28fa028410f95928123033455480911542183455940cd81222a8455491490c0a084a048caaf15524524a4287830f3e140406682130fa21bcc0678a6501b20244196823d041e0adc30e8f10819f45240668aaf0fa2084c5458c84819b2aa4559853b0197181c09040c99566181c55440c58a02461c3c782d11d821c4400840bd98ca084a05dcab50f3e2ac434d869d155a1c3c3c086930d22091405e8a83153a02ec3b98157153e0f7ca7a834908522a94532839f230e4ebc4388aa109ea42bc0109503098e08f405283cb155102f634d8ab515621a7455687810e1e02f434940bb956a2ac434e80bb155902f60f68a9d15620b8c7ba908915664a3c3a9925d154a2edc532406b95622ad4035869d017901ae55a806b017b479c556406b956a2a7403590d9150502ee227869e815f2bcc0108b46815b008457940958d32525c349409185f20cea044c33b002601f654182a1050d01ee6c18c4f161501e67998fcd09aa3f4203bc6330bb501b62c9822280d710c435c4069865217e2033c1491c2901263bc8048803306dc00c40658eae39d2031c009149101863cf846280bf1b641aa405d8f4207ea02dc75500510166605832480af0ff41b3405582fa0312029c1af01c901262208c7e808f0c8c2844045858636ca021ce331c8900ee6028f5c8073008486a4037894e1bbc9e58458806702242ef8484804703e40ef95ac803b008c00e8fbb0c923ef2011c01d1f76001c73d80230aee00747dd80371d7e001c73d810d02d6375ca0881332512136c26f84d7006620340d78fb51f7e3edc3318819224a054c0348f59073a0e647d98f9902521714abb4023803a00dc76e401d8086392400e802300723c8c01d8647006e3afc0038e7b021a05aca3982070ad620b440c89150b2e3ef42d192f51f6e3ed4a45853b23a1010e00e802300723c8c01d8647006e3afc0038e7b021a05ac7de820725ea20b47da8819122a165c2d183111f6d007600e80398caa008a015c2010241008e0118f2300a60482011d06d031e13bc01b8ebf000e39ec0d794ae803b3c8c01b8ebf037a3ef2005cb230c0e2c62003c02b030e4c0c00e802b00163bcc6578007006e195476e823d03ba3ecc0fb9169214e2a0c21c8b24803b00ac0058ef3006e1cf4a88400b806e3afc00581c91f79002e01b8ebf022200ac083800b2bc200dc75f8fbb1dba0102005c00b1f7649cc015400b9036209c00e8e4900163ed426d8575004600dc75f864709923ef2011c885104e00e46f9946f1ef2142c0118fb6807300dc75f81110071002e01b8ebf0222002c6f980398122066c2fd8fbc803b00dc75f81110056041c0c380930072018c032805901d603bc6f98f7d079a00747da84e90a36022c946894f203500760158187079a3efc2e38821113220fc425881b020e00dc75f80431eb200747db84e301160cac13f8f992a723d0c964931705c6011c354401d8cfa0072021c02b020e061c01b8ebf008a375caa0827909c63edc23d801d0fbe19ec10b825906020bdc99189a28073024c01b8ebf02e2207c403881b022200ac0838187008a502c17180431efa0f347df927b1e8609fc04584e909c63ed47db803908f6007413487df0cf63d6410b8258808700dc75f8171100e00ac0838187008a35347ac850f1f7e137c139927b281a4bf47a18fb5265237ca003c02b008601240038caf00ba5202003c0431f6a01247dd84db006e3afc7798fbd000e15d42644007800e00aa024c0490bba5754015404989de00ac0c392dc808700ac02186550056010c2c284eb030e17d2021c043006e32047de8fbb0b2e00ac75f87af256237cc0248ef3058a5202021c0370b7a00ac6eb80431be603fc28d928d25a21bc443b4043806e3ef47dd859700563afc021856b29020152021c0371f7a3eec2cb8ebf0086015677980498392174a021c02b030e00dc2de810709c209843238fbb0b2e3afc65794810e7a4344724951101d6000c77a84df26f217147df402b9e463ef43258121008600dc75f8f23007600ac2cb85dd2c46520c779402b9e4600ec02180371d7e3ef40de816d0092015402b802b02323a6ca3c8ef31c9214841cd40579f7a010c791803b009201542c28fb50b0e062c01b8ebf037a04fc02b8e9b28f23924290853b0a82016c4ea823c80b74b8c6f94057806e3afc7918fbd037a05b401380571be62e64286823d105e) (ReplayFast.packedGroup 6 0x8f4094869f02aa03540a28351007a02740268169a3e60e3a026d4ff05e64a7c8dd82a50e2e0c54a4a804d04b500f60aa80d5028a0d44094803d236a3a0a01ed4ff052a05a4a7f803c82d30a9438b82f30631058e11e803d867600f20aac129028a03540a88154807b01f401e4155a9fe058c36a87cf0f0642741c881550479058ea7f833b20a60df411e807d1ed23db40e18f0882a304a4a7f82a5047208fc34f871728a2096ca6e40d5825253fc34f8151054a1c5c69a815124a6523438b82a50fa2006c1a8879f0ca6058c1c793dd298a03540ae82c10a32430a0aec7d1003605720b1c653219a494c1bf91810fa205763da8bbf00e7045458587d10f6a3a047168073162105460a281a30fa204a41a894ff0ece05440fa815d172201e469592f302b617fc9fe83730472275ca99822682bb04a40a881f5028a068c3e8869f0342006c0a9c163010e021462a86ad08b505463e8801b22c205161a881290fa249d41fc82ab028a006c8ab81f2828b04a41a883f924ea050611e805f039504a622887c10f861f4432c8141047a1144227839107ca0fbc228844f0f3e04a40a291b521da28ac93b81ed02a24df40a9414587ca1144227879f02aa05a41e281450ece049c0ae4169852a28ac0f6412987da0f941f78451089e1e7c361811902a205540ae814526fa0a541dd92771ff607b4094853682bb525429c4155867601f47024151a64631da0a0c44f084e1f443da8a8302823a0471681150ea62af458883b324ba45645379505012105062278a8308a208f432c87c10f861f442b5815502ba14ec2a0814f001a050472380df136a00949e6816903fa05448b2416988a208f42279313028a01f41f1415d847a1f442e38197002a2c7c5a28ac7168e2cac3a9924f118a28d20aac56b08a208f432c844f0fa205542e38197002a2c7c5a28b7d158e2d1c5958771029a1d4c9d890de82ab45cc0a0814f8d86053a0a9c07d09363d9a03dca83177e322c194807a82a30ecc3b1414fa90e1b3a0a2c44f078a4a7c98984132a0a4bdc9be41418afa05020a1c4e3260105060f7823c8237021c9559170815302a453740398072046c4f54137802e041a09ac61b08dd04c630f845e82530a148aa4039807227aa092c4210039046e0108af4821b1b2c21a8e1c81ff2a0c87b8431159903be18980b58ce22a0a04bc1b50b0101e62af8d2a80df1b0c909405580de083a026c081170101169398043053e0fdc3a0938b053e011408681e107e2078c22680432a0a11441fb874126fa1e843a3893106b24d0c02a86f70a72032454182d920ce013403c86370a7614ba03cc7410e9a163c71c82df08162c545658577075239da02ac29f008654141fb874126fa1e843a38931219e0c1a026c18d1fc5011614f804307ee1d049be87a12a0a1d1c49880ff0416063c86794f10e9a0d6475b8159041e4d0c37882d9008a0c1c05a853b0a3600bc5cd9499093a1c4c387871a808704340ee80430cb2083a021d37d01fe04340ee820b031e083c323841d26ba28ac75b93ed053e24a43d094612a92025c991811b13764334102870f0f8a380c2b2960d11ea007400981a7292a042c09385c30cde19a473e8079008603bc02681251ec23a947b18f550b3e0152092c2e7150501363758ecf009a3ec2091cb5f0a6618cc64c411b8f420a7c9be954901fe4c8c494906726fa03fcaa4810d083a07749f686f708ba3bdc3d09461206a082c0c78eb7003a004c85484cb0b7a18ec08d410da6fa03fc14f87a125225184494825d1eb62a0c33891fb0e9a1d049be9291021a048cad1858e82474df494887a128c203fc14f892904ba025caa491fb06b2069c54193d1005e14e47ad87410202048c102870f024a4c8481e91be824b1d343a3933b222a3304267849c824706bc3a380ff0cb24cec99f8cc10a5e392c71c8a891c7611ac72140439c9e391472980431bfa15e41b08c66823711ac7d74117822e349c30b8d20822f187c30c8d5c8223435457a410da41632ba078c24d1d6503ae0e581f3047902a653c80eb01e204840548a7f01b20444889810c8223181c53e410d894e1d9437793cb0f1e51f409a90191b01041e8c384a70dde147c2788f4481d702a453f879f0a021c5437784a701d504160d480f3832a3b6a078c0f10a7629b2078c0a914fe480c53e80a90a4203640398a7a8153036405486310c3629b429d8120815329e40548d0b14f603a68c3869b0dfa436c9af8948815351f43da8a7b01d21d5c04880a90e7103a653c8a7b21b6251c46f876d230e1a6ca3e92450f12171c39c83bc81b32cac0708b3101b22cbc379937f026a03a2075cdb30a3d03a606c8b2f27ae03845988213165a29cc59580e5163217343b086f326fe51f480c8f2101221d5c42d8b290f1e080c3c0870f012b4f6404a40e58de64dfca3e90190ec2129c8e540d996562cb453980d90ea64e0c9db40d996562cb43a980e1166229cc38086fb0dfe2a0c5948afb0f0200a411e925301b22b02070cb2b054629ca06cd10115ad033e014823c812303240488a9e81932ac4050caaf019e2acc0648aa901422a8c0358ab50eda496c4a287e30ea655fc3058aa5128e237c2e789b0819f01ac55a80c9155e0a8c532875f0ce503260508aa100422aba05dc605024102860358ab5155e024454f80a115660a8c8568a648143)))) (q (q (ReplayFast.packedGroup 6 0xd1c1dc8757244a0ff4033879f16e62794614842d19ca1c5c14d819500ae49e42a58ce910fe402c1148869111a0dac239812b063e433ca2f87650de24ebc2d8809b05b501ae0d7864700d62b040428b2e80d7006c0358acb15761b843948a8308a6507434f81f708da2b12035c01b035e10a404280ad00d62a0c91280739ffa0242035c01b160a114ca0e937b0d3e07dc39d8e5900e62d02028c0c100ca00f43e88b4b00d6006c5818ac908522cb40288a8308a650749bd869f03ee1cec72c8b3f00e718ac7e0406b8fa201945a5840100d61d44abf893520162cb42008ac9085248a40ca823c80d700f4060806500ce1e7c03783b1165a2b24590823d032a01ea034c06501821ed408a87d100d22d2c03287d101821ed408a8069159229ec3f482290f1e26ca034c64700d61b8406a80eb035e006c0348bc517961ca45a88ba508da114c34f8bcc80d306bc03584010ea655fc49a86e10c8e0a44196851700d2046400d807308a61a7c56240698dc20cb420087532afe24f44298291057610ac380806907b643248cf8caa80e7402c60c8c23097201cc34f411999be1c3c3c08da326f6307a075c64701aa10043a9957f127a23940758291065a2154114811900c62da488f878f16cd046632380d508021d4cabf8935201603f687a8ac081d7191c53380d588021d4cabf893f200224d4805893b10e62d94042406b94fa53d45654065818200f43e8806b01aa03ac56f8ae12c8229a41968a9315b61c3c3c0869f26f6109c0328a8281d700f456f80c10fa200f403580d501fa590455b87532afe24ec46f83b328421a6c8c380eb08662ed453440d5968a343c65a8bd70ea628bc49d871911be33d49c1942080d7030401e87d101aa2b7455b801b15be0ecc3b9804f15c22b3c3a98ad71ffa1e541e2806b083e0d14995840b000224ec4308f9681ab00f406a8ade80f7053403d40d5807a2adc01e8add047a00f456b80c100ce03543b3806f007a07dc060806701aa1d9c07e879f00de0ec401e814d00f618347fe81d881fb00f49ed40d5807a1f4406a87530eae31e206ac0c100ce00f43e880d501d610cc0a7800d023203f4639860d18e1046668386ab0c5e340207ec3b30dae4caa075c71916ed0356060803d0fa214ec06a8b7b2a7e2d84abf8345127621a41b740d581aa341c67b863323261aaa06ac0d5124a1f8c995806a81ab1dcc2e740c18f6a045401e8ad3088e05743da81150fa21e7c0608ac716d63334370875308021e9422189351836402c38b8b0b080210b403b819521ea32f4900860d051a2f1c1e88ae48183111c3da81150fa2191c740842906921dcc1d987530802166ca508d8d10e2223c492895b076a0e942398475284209cc07a84df0fe24b1c5fe8a0c810b10a43f7408186a62e7411a838b04f6473203dc62f03523a3a037c06f001901ce213873480cf177400a40658dc20ca42068a2f051e2a4c33f893c80bf100421685570ab2225449a8d8880a32d1433a8b02809b1b84060403d825200f4026805103da19643e881a10346006c032835100be397c3da865322c203f4152871724a60464039405f83da1a7c00d815303da1d9c1d3879f0f06056c5228d2b25f60dcc1198459060d01463e88129009a196401e81ed003607cca7f923b01fa2e5a026c1290cb20134028848d0479014601e81ed0252013432c806700a202741c88351007a0e9c0a8816880a31c5434f8051054a017a033c1290d3e019c8d39191231e0a9438b83150102407a033c1290d3e019c152871700bf0c7402f94952b85019e32c804d02520146a7f8162809b196401e812900a243b4033909d010a01fc8c7948d067e01eca7f823d00fa013203dc1232ae50146361803d02521f443cf807b07f21d043a68351088a163c028407ba1a61964094814080cb2c0c1d98aba807b196401e405f8e2e421201ec0650252017c06a87d1007a06bc14a806701d606bc8548295023e1a7c0af909d0ff2021c93b84cb009a449c03d40eba91a4272033d485213900f6094869f00be00f43e880670e2e421492990cd0e7653b421240678252017c06a803d0fa208f40fa809102922a0c34f872f15061a7c0338b45126e2b22033c40b00ce2b1c56283291525019e3ad87950ee60d1421889371f3a36fc6528b2b0bee492a032c05f025203aa02fc0650252019c0a1805f22e61c5477141438252019c34f8065007a1f443cf87b503e2050c9ee90fd15061d043a3874d26a606142c786d08287019403381290d3e1e0c5c886d507f21d340a1941b0b75050e3da8115032d019e3e88065013a0e4400d915680cb523486982ed02520a9438b869f028a43341fd925321a60274a4680d5007a1f448fe8065028603f408c80671a7a34fc6a18d4119061bec531406780ce2e8c75c859d1d6904663cf91810582046428c90c30036069a032d0cd07f6494c3b581290d3e52343e885c7002a4f1c5a2815513ea05bc56387571fce24943f1886700ca08a40b58d7123c62edc5f7416b82d62cf20b7cca70ea61e3449287e31fd6129c63e416b8cba0eb449287e310ce0194114816b0f321564510416b9b061d5c3d286df2171055600a8b450b8e1f443da8cc91a9e321c69f8d550cba1e545108559161505162789077231a1ab206ac03d078901361b8804d03ae070c710404d9c7606fc788403d81aa) (q (ReplayFast.packedGroup 6 0xee401c80ad005e02cc15780290eae000419686e529ea01ac6698fe9125623947c98afe8003016c000876f0ee2359a000c05b015a0f3c0008fe903ed0006000856b00b60ee401c80ad005e02cc157802908060d1c0d78757124a248c43e8867117e45441b58253022e33542e690df0b5235ec2588d268003016c056803908060abc1a3879b079e0d743ab806903ee106c3b88fe90002249494a8b1080d30ee401c802f01660abc014840305220d1c3ab832d0dca21ac114875f00921bb499b8fee80b70ee401c940f01660bf40174039809200e409040518f1e240404a4039807253e4059802f07be0024024957b07720d1c3cd83cf06ba1d5c9128a83283a00540fb87710aaa154c6e093ef2552153a01cc3fd005e02cc3ab879d00a21bd401c805b1fd22494497887d10ce400448c8a830e2e0a6c56382e10931016e1dc8347079e00bc05981af0eae07dca0e8a8308563d2c48c928910fe21cc88240398dea0ff41e7802f01661d5c3ce92251506507422990e5053607dc7f48925125e219c80080390012016c34f8501034a4e7424c403987fa1d5c1a383b901660f3c0179225150650740fb8fe9124a219c1b4822906d6248c45f85cd0ee206bc0348131007215643c78b0a80d301242a34051805202a4535804f14f100e660485a70852094a017c35d016601240f6812101aa1db43ab802f2272248c7ef951f1506014401c86250a5e186c03493a5158100e6024835d01660354090876d005e44e44918fdf00a20f3ca8f8a83140207b43ab878b21e24dbc01c806915750146086813524dd00be1ae81ed01aa1db43ab869b005e21b41af402f8d360d74059804903da048406a876d005e1c0c3858709150600e40288e9900d313e421b9087158a2ca41fd831f086a186c034405195b6498c31440398092048406a87570a5e00e40fb8ab70b9a48d201cc35d009202cc06a870b15061c241e2812100722b0455d860519e22ae201cc70b1506113402487d916b500be1ae80b3009207b409080d50eda06bc3ab80512af600bc2e6868f0a5e2c6455f87b7068a251c6a588690c0a4a24573904b06d500be02480d502420144abd869b007200bc56d869d15b900be05980d50092048402885c70f3a007c1f581a30ec2157c06b802f0e9e0d5c1c2402f81ae02cc00f81a103460fac2cb835d01aa012409080510b8e07b40d787570e8e03ac260802f055203d41a290751a96251c944886910e60db4686958e81eb1a6c02481211582461c3028ab880a31db43ab8fe700a2248c5608fdf233503ae16b85bc81af0fac2af87610166007c0d0835d009203543b686250f6e251c46f8fe70b8e403c98685ef090e01fc2a7403986ba02cc02481ed01aa1db43ce92630f0a18943db894711be3f9c8f885c70072007c1f587610abe1d3c2dd84c50a7d00e6931804915a61f649eb803881ab0d742b6804901ae01248ad40b38092048411e8201077202ca05fc07d1e2102ce1ae80d5047a03d407e80bf0092083c3c1879d0166179c30e838716161c54a42860f0dda1d7c28086dd0682478205fc0b30abe1d8402480eb0c3a0e1c05f8ea7290903f611e80f507720804089835d01aa00542e680fc822708f41dc835d040201241078b19078a187478d40fd8092160a07ac23d1656187410083b906ba03ae024863c806b04243ce8049006a227c163908880d71dbc03540d581820d74024820f07720f143ec8f1c8183012401540ad80920482050c7d90039026e7d685771cf1021603680210f2101ee0708b308093012489e406f95ea0a8c535406b8d3a11e2024c21100d62d14024829880db00845784049913e01ac76b8ab1168a1bf4001864707f6105c564828b03da4244086869715be2cb41a29327129201244058e8b11a24ecc6a5831f066222ec122823d02da2a0c4db828d0d8a520c089862d0a522c0a035c89f00da1ea48d78ed700d60eba036c7a7000601b4124842f00de003467783e1157901beabc806d8f4e01ac0368add214629e2036c7a90f4e0fec035806f214629940368a6680df1ea43d383fb00d62adc036800d177101b6a688d6d128d01ae151806b113e0fec3d387a9082a01b4563876d014208f46b68947299a2caa036c091158e54d45418d6d086a1db444889471b22423418f90871d3101ae151800313d500ae015823c80d3446c3dd40678fa6000c3ed40659d6e05643564063ac82049202bceb31e2e06f47ce4051886a0ecc7e5404d82024d0432d403d80da004a006ced70121000e3da87d1007a04540608065009a2d1c5a2800d035e191c56384010ea60d2421483b30ee6166ca508d8d10e2223c49283a108ea11cca1080f504e6137c001400d958e15c41a483b30ee62d1c3a9859b1b1a21c41d08b1f02920032026c06501821ed408a803d0fa21e7c323806700d20144035804d01aa015c3b3806f0762018ca2a81f700f62cba031d0210599015e32387b5022a0194028804d01aa0ecc3e8803d018201a403583c51422107c7cb81a91dd2515489d404d8fa200f43da811501820194034805100d6013402b8090809b1f44565806900a215bc01e87d10f6a0454060806500d610043709427126a402c02686bd0dfe03f40318b6880af019c1fe875707720d1c02b86e1284e24ec4348a3b06d608a43b2836f216e01bc34d89550ee2333c3068ae680af) (ReplayFast.packedGroup 6 0xd6a74809080631ef4252401f821e457c099400f80aa01ec02d8035001e0124090800d168a2cb453d85590dca0cb4042802916063e4c27e890f215e180c3008193003e00c2042c049041e00ac788407b809204842cb800d0a5e04c431180ce80b71bb402a805b025a003a02dc0550092000404881210b9a003c2cb800d00b6105403d80a900520214024812127f210a4b014085801a00a42cb800f00920004048841500f61d9c09085cd010a39642f793f927ba0dfc1d98ba281530124107802b1e5d02162b087450b2e003c03d804902421734006802909a24dec01a800f001a2a0c03e842b1f0e2b6c2588ad080f7005456e8429158d016e00093250121015602a800e806b003c01a8055884e03fc08680550002562c048405585722d3201ac597001a01247ed80350be6418c19d800f084e048402a938d0062173402d8029047a06a40b28e1a80b7012400692a480ab0124006833b001e02440008b2d0062021457886f31dee4a9201ac00d263d00c6a008ade801f003c018800d00f500c6007800d14e600c402481210b2e2cac00a832d165a17340548f7e801f00c402481210b2e003402d8035010a003c5a280010122015418d887915ba13bc2a78029047a06a439140558092016c01a8597006202140078b450242185c2e68fc4801f0124090800d002a01546fb832d015a193c786820f222a00a400740ad801a01247ed9063172501560248121001a02a47bf832d00a902a6024800d1fb6418c792802b00524a9201ac03500b5021602480ba80b700c402481210c2e3f22018c0490242016c302800d0062015630180948063016c02481210c06012402a87b50242016c30282a315de1bccab183fb0eee18843dd8085128a21f405680a907ca00c2054c6c5054602a456e40ad80aa1ed4024812100b6252c46d860505462bbc379956307f602143bb86210f76251443e93650326007c56e8291015343ec5634095815229aa042c0550f6a012409086210056083c01a8f3480b7015400680e080ab01545988b2d001a29cc0248121010a2a0c190805b08a2025202dc0490242083c11e802b0c46016a042c44f0109025656b8f2b158102162298ad7158243a411e405580aa064c0428095169a0004048884d08ad025602a8085169a064c0008091012a12246624095889a56ea042c0490242185c2cb879d012a02b43e0808508a6083c11e802b032a539455b8fff13b5021602481210b2e003419d807d010a02f400a8f8b016637dc2e681f912ea2b2205eca79038e2b1a059c049044a0482042c59715ba021456f40ad812a0124090800d0112114c107823d032a2adc0a6870715bd025602481210c2e025202dc00d00b5021600a811c80ab015402481210c2e02b404284530092048430b80ad0b2e00345418455005202cc2e6833b00fa39447c540b395922b7c47f8b02815b012404ac00d08a2113c107802b00b70cec05f40558092048430186050c2e2bd458b947d012a2b8c1f2801f00aa016a04ac0490242181457a8603162e51f41fd800d14fe156430b9201052222047f888e50d7643cc5a440858092083c0d4805b80563b6a006ced700920484006805a80d30124090805b812200044b6400d80b60004006405b9dae0124090885f00d21d840428b4d00b62d1400a90a315be025454190e50ec201243ce851301a1025604881ed28d901a63ce8ed700d20314a3e4069809201a2042c04902421ed4042405b9dae02440008049024225b476b809100b600040248121010b2cb4301915b1625016e04a80851dae0244000805b06865074541809115be2d141fe81ed2181025676b8085035201240488001047a0484060820f165a2b7c30e80f2810b016c3a090a280b7012476b80910002016c473806990be048202dc0491dae02440008b2d0242016c3018b1280b70124090809100022cb43ec860527ae2bc202cc603024100d602487d8805f0a441ff879b0dfe0cb487986e5121e245c43e88512a62400490083d729ee13dc27d84ff08ee0d3c1a690950e3d0026153914b0b310006059802f000200e422880490242002457d8b0100b22be4098803480b3507434f8abb226a2a0a01cc059005100d602481210c0600bc02480b302423fa449290af0ab217343cc80090002007c1f5819326ca1afc6c38a2100522aea004c02f009202cc090800108a20ee41ae83c500b600e47f4861f124a42bc004802f009202cc090835d0772000422883c500b600e47f4892d0fca187c2e68b2b002a19447cd803503f22e3a02dc0490242507434f8a8300b618645948b2b0aba2b0202dca830a4201247ce8431158e0ca49988f6c8073148401780490242000458f8abf1632095c37f80210c062a0c57383eb0de611840548761081243cc6b68910801313f4301847d26c900061dc8001005e0d740568add001207dc00a85cd00722b4430f80bc807302b41ae80b3001207dc2e6800115ba00bc00a80cd0c2e2b5a004c00106ba02cc56e80ad077200bc3ab941d15060ca4380803915a200248d591c3068a1dcc21893a121761adc7834039a83a2a0c290808501ca580a000c039052200bc05983b9281e000402d941d0d3e109c906812f10fe0cb43528c2480b70f3c056805b0b9a07da02dc35d078a02cc0178039055e00a40248e5106ba0f3c01c82af0772100c7ca400180b6))) (q (ReplayFast.packedGroup 6 0x2b5c305863315a6065c884855f15c6484c69580030f06051c1bc800680a7012409080b315ae183429d8ace80935814059404580b6014c022805b01b20124039405b8056032a02bcad70dc20114305863101d22b4a029d1e1161500ae20084b300b61d4c024809115a20ecc015810d01ea15bc501402b809202443ae83fb006200ac0fb846d23ce2b6a015c0270f3e1d9c03c878300560e0c47d8074808b014c010804508022b3a029c04500a604443068ac10a0a2b5a029c05309660112029c02d047a012404883fb006245240fb801502ce05348c2812120e61ad43a383c307190116024809107f602bc05e811d005a08f40189149076602ec0b3814d008a3aec090929f206e1ad2024c35d0251010e3b284a70cf2130c2c5403d812200c40318129003900ee53980bf0c16183404a403988a2009a017d4a10ea610042148d8d111e193c23a4027800646240018d490f9600e43e48133004e07dc5808add1506376c59e40278006352400a87c902661e7c01387cb0cb61cec01c8209150602948e1916b280e3f247e3859d0b3e172c7e18ec5237e47445fb4027804e000c6a48133035e45cc3e48053005e35fca7e825f01dd00be0018d49026606bc8b981a9005d00ae00180590cb5002e01580030072002c32d84510f06489c227823d222e08aa005c039089e002c1f284510056000ca7e8013008601f2005c00b0072114401580278006034a005c03908a21e0c945844f084e00ac001800b0f0200ec00a803d029a01243178eff00e2071472b80f901be009c266404999c603542ad8c1f2a0a545c635403d9d223b340e6862f1c26156c07c9505206e326475d403b968a2b1c0a68e911d9a073470980f9076640dc75d40398056000c86c803d00720f1494f94ff048d00e63c0803d203a00ac01c80030f0601241c4804d0cb600ec10e40539872025a024c03d007253f201ec0390056000c3a38133013e1e0405a8d7f04bd00e601580030072004c01e83c529fe01f201ec039150600ac001965718c2076c3e686c90f021ceca798670807300ac00191690f021ceca76833a805f025c94581d080570904091803d0f2a002c3c0878300a61734024802b08a200e409894ff078a055c04880a31f522ca457d95d72ad100ae00580530b9a1e0c107823d005e489c01589da80a7014c01e4049809200f2029c607165901260798112808b01fc11e801513bd00f600587810f0601fc06680a9002a1734017803901824194042402f8f061cec11e8623029a3f5476387c100c242746c58efc8017002c0178783025e2fb42418a57053e2cdc6688747007a0ecc21987c129fe0fe41e2820f213a015a01ec00b005e2cdc3c18cd1076604bc5f6878114ae10cc24f844f188a01ac6b1402f8006436403487830f0204bc0018135084e114401e80450092014c0688cd52a2e00bc6344053876601ac5c68d211ace031c125805280d70ecc2ae806d22b242fc64740458f061e04001803d019e30746238c4b18921d4c1d980150dc201ac603865b063e249402287e307f6509a034ca830f0604bc0348049818a335c5a28049126e2ac2034c7830f02038c068806d0aba01a2071c7830f02038c64983b3005e2b1a071c7830f0200f41028ae70dce1d4c0718cd319aa0ca403540e38f061e0458e87830aba2c7a029c0531eaa038c7224135826a000c3c08783007a53fc1e28c931eaa2afc541824b163904d63c087830e763dd4aa990b7007904ce0019466813f027c8d383f8825f0abc3c1803d089e00c48c4400b8f06002a01ec0310079012685f8bf080030124000801c825b00c432d412b80623aea08bc1171aea34bc6b1409f854a027a079c12101e6181c06c4129823e102c0594125854602fa000c001093502be00080ae82470004169402d800200b208fc0011421047600087c6823300048b241158002330a089c0012bb103f600095be81eb00043d640f380024a9a075c0012a5d0396000916281c300043ed40d780021f5a06ac00119c903460008cd8819f000462640cd80022d2a062c0011ae503060008b2e817f000453e40bd80022b2a05dc001164502ce0008ae0815b000458a40a980022d02042c001160901fe0008b4680f700045a7406d800235aa034c0011ae1019e000842280c7000420f405b8002590202cc0590caa000c8f391490f063adc02d856500fe46c4903405b9d6e4fb42b240598caa000c8f391490f0607842de84e30ac901561a38795128e251448e87e31945014630591e0809f000c8f340498002109201ac00129bd00c60008066805f0004171832900ce004c19d83bb20ee253a005c0010015006e3b28050801f0004031400d8002006a004c0010122107c00e8a112c31000602481210012000400686030c0a0252004c001001a29ca000c00d006a00041f58ad300aa2c5c585800f161201240908b1112ee25cc018823d0052507457b802f15050006027800900d20244000800f168a0394590404f8012024400080551699002602a8009159a013c37991af181e2b8a027c00900aa2cc40248339024100260248121001e01640248121001a239c1a188c10eba0ffc00480e5047a00a4a0e804f00da2e9c55c405983ee2c6420a947d0c0a2b9a02ac7b50092548a01ac04900b200d2017c42b005d00d65968001006a478201ec33b007900c61ff861d0061) (q (ReplayFast.packedGroup 6 0x5c004804d1c8a074c75d4017806242fc1e281ed1f5d00561a580cc80172d34a8b807a80130f943d0934f0055001e01881ed093d000e01890d9150600c4012800900060054171823d00161f2c003820f200a08aa003d09d2ca60122001c00f002a0b8c00587a1079e005c00191730036009c1ae876718260d447ff808900420abc209950501020074093957d1ade069c17a808d000e22243fe80b1056a379c6ef94fd0095001e0038410804f006c005800305c6005c8b983c5004e00d472280c70109009e0138427001e07b48ac80908037005c11e401585c6002c8a483c90052009c00a801b047a00dc1159653007d00de2d7804d18260f140f6856680530b8c09083c92292002c3d083cf01120a7c014875d148a104ca82811b008900a611e820f03da0f145044025807200a200dc0150cb5000e0019072802307041cd400f80222c44595807f0c1a003c577401780164952008cc4f00fd003e012800f0f1e08dc2618448801f00943c791870506129c007858d0bd21162007d187001e1e3c01284a721c21632007c011001e00cc01280170da6041a00bc4a713ea006a008c53b0a0200cc3c791870506005c0088711006d005e3c791870506005c04386ad0e2242d400240178f1e461c1418016804b00948c3878f0506011c35687110a7614040198043006f01fc75087a10f3e00dc03380a0808700948c3878f0506011c29e808b0316010a023c4f1230d00968c38025008e13cc02140478f1e009411b84a70eca011c261858b0316122a023c00f00661d9408b804f008e2f42027d1870f1e0a0c356867b094e142c2b587810d124f7406b8bd11fa63f3c09c8c350be601c2012c00f00661e3c8c38283094e1d94285856b1202525c0128117009e1ab433d805101ae3f4c7e78c3527ba1c9403840518f021c3c00d404f8f1e461c1418033202900963c79187050600cc00790150f1e461c14184a70d5a0094160818b222100963c791870506090c01284a700362f7c2a280b8808f01740024037881e10142038bbc80671e3c11c91870506129c3778033089216343a48563062e13cc191851f0206026404590e10bd2411c88940338f1e08e48c382830eca04ec09e8323006e04da007c78f230e0a0c007803313424092019c00f0abe1e3c8c38283094e1d9401985911392011c3c286ad09ce16f2023c4a70abe1d94019859113921e848c391a500ba1d3c2e0808706ae0efc342804680671e848c9855f0f1e461c14187650bbe1784870808b0f0a01743a78357064e475c23f8047021202dc388937d19e60f9c053400f801e464c08a803300c60282019d1870f1e1d94253800f239643843c2879f009d003e007855f0f1e461c14186ad010600ca007c00f0f1e157c3c2837b0891003e7fe91930f3e035c007404f8abe129c3b284492b96472a024c20f007d011699885471e8a0b7201ec5210a4656447d3403b8cb61934090402d9e3a3ebc2b381c1005900be9ff80ab1de2023c016c0fb1c8900ae07d937c8053002c22880ea802b0164013400d813a431a004c00b20e5001e002840b0192103485f803a800b00bc00280cd000e0024042800d0006030400a81f72316479c08c8a82802b13f40138427002a08f41e588d710e602f41a480e6802b000c0138453005602f2006c005001200340608121000a021430c80cd01220ee4003811f00c60f147cb400d82420014004802d015e3ff40568603018100260178005019a001c00480bf001e00a4001823d024243a405e4009801208f4006802e801300bc00281af007a000c0278009229201fc3b3801503ed00f60d7820f000a03940908007018206bc30e8104805f001408e402ba3ce2a0c34180a8800b001c01e8005007a001c018898b005600f43a9802f000e462c5f481f7047a166c55d805f158100ae01e802f00560484016800708020114018801d00c61d9cadd918b17d2013c0fb859b158e00562b780150d6a019403086ea808b00f40038005880210bc2258007000a2b1a01ec02d000e01145a6803d168a0a2c4a287e315362c4c7fe89b2808b00bc015812100062fa411e802d000e00f45a28045009e1ad4032894e808b2d145818077165900be0158121000e2a0c0178003009201448a48b4516061b840224051809200ac090802f0006479c0138a8308aa00348b54049805604840178003150600b40038401003a018c024805103ed01263b38003080200748f3802700b2196ca7685c7002652840244051805a00ac090802f0006001c200801d00c61d9c8f38a830b36100400e94ed002601261948ac6808b1ca4596402f800e31b4541802f00a21d4c00394030eda10ac48d80550122001c20087bf21ba001c20087bf0dc200b47fe8b10805f001c2008a83000e0a4c38593b3159100ae0038607165a00ac560402d8062003a015c3b3005d001e0038acf27e202ca003c00715be02cc015804915c62b7401680448093012409080530a762b42029cadf005602cc02b8adc80572b740038049024200ac57180270006479c22991c3150500ae0598adf0ea6030cabf4007807a014c5688049024202cc56e8adf0ea600acabf89351fbe001c0fb905b15c624f4479891f15b61c3c0018781127608f431c83d515a6007400a80210e722b3a003c0b315ba2b7c3a980490242014c015957f126a3f7c568823d29ca) (ReplayFast.packedGroup 5 0x3c0048005000600c4003800106061834037800b0c1600cc58b400b8546182c04a4007800e0012004c005000601ec0928007800e009400490bf03da0f1400c800b002e001c01290bf001206bc1e281ed0f420abc1719613006239149738df10022004c0068624802723549a6833725ed00360d786370b2e0034104813f1cf2040475d92890caa026a008d0bf03da00240058031078a001c0d782e3055e39149738df1053e4a441fc921105960b543a08d29202e0c4a005c017000e009400490bf078a002c011801101fe0374009400b800e009485f8009078a07b40058015003303fc0188f9e802b005c0038025001242fc1e295450027189431b8031001b196c2f185e5066a3182005c017000e0094004829f03b60fe400880ff01ba189431b86552541001e00490bf002e002c00381ed078a08f40ea812a80170a7c00b90bf03da0f14004800b047a008c00881cf038600347694011a17e0024003400b847a002c00880131ce238fa009c1d70386388a008c1011776481a005c0f103ae07547034009a17e0f140f6800b1392004411e80132b8200240fe4013802208f485f800b13920f140f68295195e00c47304011a17e002c4e483c503da005c1e781af0022004c0ee8187027e042c0188ef11c8a3aec0498199105220749398fad0b3e0102009c011002e009485f800b13920f140f681ef003a4f1c0964011a17e005c012800b078a07b415781e903c60074018864713923bc475d8f1d25be37c433680f68017109c85f83c503da005c048801b004a1134541801103c6003c018800b0e023c7400a87571f96171c01d40118036005c00990bf078a07b41e782af0032007c0f78021002200c477840118c8e005c85f83c503da00c432d8f1d007a593c0084021a17e0f140f680311c89007e0d781e10042007c6fd8e451c0e195c0b08e4080433a147318ef10cae0584776401f8cb2024c73c8ebb021e0664414881d122a165c2cf94631f59006601281af079e048406b8ef11cf239140878093033220ac40387fd237a37c400c81e1222a175c25f963d0136007a00cce451de207bc78e864d00323eb4a538fa6803708f400990bf0122109c1e281ed002e000c00d8031159a01ec007856703f24cb200dc6350182052c5604013802607a40044013a17e03f41e281ed002e006c01281dd03ce3974009801d8242035c3258f1c802711345418017217e02441e281ed055e191c0188f1d1cf2391400e836501da26a47a0882f1eea44ac7aa82e700260b240178df080370084018801a804308f485f80fd078a07b4107829501b64df4070802c803708f485f83c503da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39881 : (runProg 6 (evenMask 217) (s39881,get4 s39881 0) p39881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h78 h91 h96 h104 h109 h111 h114 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s39881 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z768 32),Z4510,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1504 32),Z5176,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2321,Z6902,Z2321,Z2321⟩⟩,⟨⟨(R u68 Z169 68),Z3594,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1010 68),(R (R Z4768 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u65 Z1689 65),(R Z5370 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z7173,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z372 68),Z3800,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1162,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1162,Z1162⟩,⟨(R u117 Z1900 117),Z5557,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2810 53),Z7399,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4022 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1328,Z5011,Z1328,Z1328⟩,⟨Z2171,(R Z5831 u109 109),Z2171,Z2171⟩,⟨(R u121 Z3036 121),(R Z7657 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3428,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z4634 u109 109) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5215 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2407,Z6934,Z2407,Z2407⟩⟩,⟨⟨(R u65 Z214 65),Z3639,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1059 117),(R (R Z4787 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1749,Z5401,Z1749,Z1749⟩,⟨Z2683,Z7200,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z427 65),Z3854,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1184 32),(R (R (R Z4873 u14 14) u78 78) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1977,(R Z5721 u120 120),Z1977,Z1977⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7450 u111 111),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z637,Z4114,Z637,Z637⟩,⟨Z1364,(R Z5054 u124 124),Z1364,Z1364⟩,⟨Z2198,Z6253,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7711 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3496,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u114 Z908 114),Z4730,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1566,(R Z5274 u124 124),Z1566,Z1566⟩,⟨Z2424,Z6987,Z2424,Z2424⟩⟩,⟨⟨(R Z280 u78 78),Z3719,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1107,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z1107,Z1107⟩,⟨Z1802,(R (R Z5461 u91 91) u124 124),Z1802,Z1802⟩,⟨(R u53 Z2732 53),Z7260,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z488 u78 78),Z3880,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4896 u14 14) u78 78),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u104 Z2065 104),(R Z5758 u124 124),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u121 Z2934 121),(R Z7521 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z714,(R Z4244 u124 124),Z714,Z714⟩,⟨Z1418,Z5086,Z1418,Z1418⟩,⟨Z2239,Z6513,Z2239,Z2239⟩,⟨Z3244,(R Z7779 u111 111),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3548,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z970,(R (R Z4750 u14 14) u78 78),Z970,Z970⟩,⟨(R u32 Z1608 32),(R Z5311 u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7053,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z329,Z3752,Z329,Z329⟩,⟨Z1128,(R (R Z4824 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u68 Z1848 68),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),Z7333,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z541,(R (R Z3984 u14 14) u78 78),Z541,Z541⟩,⟨Z1300,Z4938,Z1300,Z1300⟩,⟨(R u121 Z2117 121),(R Z5795 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2978 121),(R Z7626 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z737,(R (R Z4358 u91 91) u124 124),Z737,Z737⟩,⟨Z1474,Z5146,Z1474,Z1474⟩,⟨Z2272,(R Z6763 u64 64),Z2272,Z2272⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z791,(R Z4558 u109 109),Z791,Z791⟩,⟨(R u32 Z1511 32),(R Z5188 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u46 Z2353 46),Z6907,(R u46 Z2353 46),(R u46 Z2353 46)⟩⟩,⟨⟨(R u68 Z173 68),Z3602,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1016 68),(R (R Z4773 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u65 Z1700 65),Z5380,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,Z7180,Z2647,Z2647⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3809,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1167,(R (R Z4859 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u117 Z1913 117),(R Z5568 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2820 53),Z7423,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4033 u14 14) u78 78) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1335,Z5022,Z1335,Z1335⟩,⟨Z2182,(R Z5848 u120 120),Z2182,Z2182⟩,⟨(R Z3073 u64 64),(R Z7672 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3445,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R (R Z4639 u109 109) u124 124),Z864,Z864⟩,⟨(R u32 Z1554 32),(R Z5220 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2411,Z6938,Z2411,Z2411⟩⟩,⟨⟨Z228,Z3645,Z228,Z228⟩,⟨(R u117 Z1067 117),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1760,(R Z5414 u120 120),Z1760,Z1760⟩,⟨(R Z2692 u50 50),Z7228,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨Z436,Z3861,Z436,Z436⟩,⟨(R u32 Z1191 32),(R (R (R Z4878 u14 14) u78 78) u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2001 u40 40),(R (R Z5729 u109 109) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u57 Z2916 57),(R Z7460 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4150,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1395 32),Z5063,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2214,Z6409,Z2214,Z2214⟩,⟨Z3199,(R Z7724 u111 111),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3503,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z930,(R (R (R Z4736 u14 14) u78 78) u91 91),Z930,Z930⟩,⟨Z1571,(R Z5281 u120 120),Z1571,Z1571⟩,⟨(R u46 Z2455 46),(R Z7000 u64 64),(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨Z302,Z3726,Z302,Z302⟩,⟨Z1114,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z1114,Z1114⟩,⟨Z1813,(R (R Z5469 u91 91) u120 120),Z1813,Z1813⟩,⟨(R u117 Z2737 117),(R Z7286 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z493,Z3884,Z493,Z493⟩,⟨(R u57 Z1248 57),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2078 104),(R (R Z5764 u109 109) u120 120),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2940 121),Z7567,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z718,Z4275,Z718,Z718⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5093 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2243,Z6533,Z2243,Z2243⟩,⟨Z3259,(R (R Z7795 u64 64) u111 111),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3566,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z980 4),(R (R Z4754 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u32 Z1614 32),(R Z5318 u91 91),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u114 Z2601 114),Z7072,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨Z334,Z3762,Z334,Z334⟩,⟨Z1137,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1137,Z1137⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5501 u91 91),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2762 53),Z7343,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z546,(R (R (R Z3991 u14 14) u78 78) u91 91),Z546,Z546⟩,⟨Z1310,(R Z4955 u91 91),Z1310,Z1310⟩,⟨(R Z2131 u109 109),(R Z5808 u124 124),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2982 121),Z7634,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z745,(R Z4363 u91 91),Z745,Z745⟩,⟨Z1481,(R Z5154 u124 124),Z1481,Z1481⟩,⟨Z2281,Z6819,Z2281,Z2281⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R Z4578 u124 124),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R Z1525 u14 14),(R Z5200 u109 109),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u46 Z2360 46),Z6915,(R u46 Z2360 46),(R u46 Z2360 46)⟩⟩,⟨⟨(R u1 Z180 1),Z3616,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1032 53),(R (R Z4777 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1723,(R Z5386 u120 120),Z1723,Z1723⟩,⟨(R Z2660 u113 113),(R Z7187 u64 64),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u1 Z398 1),Z3828,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1175,(R (R (R Z4864 u14 14) u78 78) u120 120),Z1175,Z1175⟩,⟨(R Z1947 u40 40),(R Z5584 u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 Z2844 117),(R Z7431 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1339,Z5028,Z1339,Z1339⟩,⟨Z2186,(R (R Z5869 u120 120) u124 124),Z2186,Z2186⟩,⟨(R Z3077 u64 64),(R Z7687 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3471,Z35,Z35⟩,⟨(R Z889 u50 50),(R Z4699 u124 124),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R u32 Z1558 32),(R Z5232 u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2415,(R Z6958 u64 64),Z2415,Z2415⟩⟩,⟨⟨(R Z253 u14 14),Z3672,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1087,(R (R (R Z4796 u14 14) u78 78) u124 124),Z1087,Z1087⟩,⟨Z1782,(R Z5421 u91 91),Z1782,Z1782⟩,⟨(R u53 Z2722 53),Z7238,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3866,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1202 32),(R (R (R Z4882 u14 14) u78 78) u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u104 Z2010 104),(R Z5743 u120 120),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u57 Z2921 57),(R Z7482 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z706,Z4190,Z706,Z706⟩,⟨(R u32 Z1400 32),(R Z5069 u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2223,Z6457,Z2223,Z2223⟩,⟨(R Z3208 u110 110),(R Z7732 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3528,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z941,(R (R Z4741 u14 14) u78 78),Z941,Z941⟩,⟨Z1595,(R (R Z5288 u109 109) u120 120),Z1595,Z1595⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7021 u64 64),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩⟩,⟨⟨Z307,Z3732,Z307,Z307⟩,⟨Z1119,(R (R Z4815 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1817,(R Z5474 u91 91),Z1817,Z1817⟩,⟨(R u117 Z2743 117),Z7295,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z515,(R Z3963 u124 124),Z515,Z515⟩,⟨(R u121 Z1268 121),(R Z4906 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z5780 u124 124),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z2946,(R Z7577 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z722,(R Z4302 u124 124),Z722,Z722⟩,⟨Z1453,(R (R Z5099 u91 91) u124 124),Z1453,Z1453⟩,⟨Z2256,(R Z6557 u111 111),Z2256,Z2256⟩,⟨Z3293,(R Z7826 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3574,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z987 4),(R (R Z4759 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u32 Z1623 32),Z5328,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7115 u111 111),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u4 Z345 4),Z3787,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1151,(R (R (R Z4846 u14 14) u78 78) u124 124),Z1151,Z1151⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R Z5506 u91 91) u124 124),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7352 u64 64),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4008 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1315,(R (R Z4963 u91 91) u124 124),Z1315,Z1315⟩,⟨(R u46 Z2143 46),(R Z5812 u120 120),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z3002 57),Z7643,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z754 u111 111),(R Z4411 u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1495,(R Z5162 u124 124),Z1495,Z1495⟩,⟨(R Z2292 u124 124),(R Z6838 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z4586,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1544,(R Z5211 u91 91),Z1544,Z1544⟩,⟨Z2403,Z6923,Z2403,Z2403⟩⟩,⟨⟨(R u65 Z207 65),Z3631,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1043 53),(R (R Z4782 u14 14) u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1738 u50 50),(R (R Z5394 u109 109) u124 124),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R Z2665 u113 113),Z7193,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u65 Z418 65),Z3833,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1179,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1179,Z1179⟩,⟨(R u104 Z1962 104),(R (R Z5683 u109 109) u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2848 117),Z7439,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4043 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1349,(R Z5035 u109 109),Z1349,Z1349⟩,⟨Z2190,Z6061,Z2190,Z2190⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7696 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3489,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u114 Z899 114),(R Z4718 u120 120),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u32 Z1562 32),(R Z5264 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2419,Z6973,Z2419,Z2419⟩⟩,⟨⟨(R Z275 u78 78),Z3683,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1098,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1098,Z1098⟩,⟨Z1790,(R Z5429 u91 91),Z1790,Z1790⟩,⟨(R u53 Z2726 53),(R Z7245 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z470,Z3875,Z470,Z470⟩,⟨(R Z1229 u96 96),(R (R Z4887 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u104 Z2057 104),(R Z5749 u120 120),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z2929 57),Z7501,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z710,Z4220,Z710,Z710⟩,⟨(R u32 Z1407 32),Z5074,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2235,(R Z6491 u64 64),Z2235,Z2235⟩,⟨(R Z3233 u64 64),(R Z7760 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3538,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z966,(R (R Z4746 u14 14) u78 78),Z966,Z966⟩,⟨(R (R Z1602 u91 91) u96 96),Z5305,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u104 Z2500 104),(R Z7036 u64 64),(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨Z322,Z3738,Z322,Z322⟩,⟨Z1124,(R (R Z4819 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u4 Z1828 4),(R Z5479 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2750 117),Z7302,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z523,(R (R Z3976 u14 14) u78 78),Z523,Z523⟩,⟨(R u121 Z1280 121),Z4920,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R Z5787 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2952 57),(R Z7596 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z732,(R Z4314 u91 91),Z732,Z732⟩,⟨Z1470,(R Z5112 u124 124),Z1470,Z1470⟩,⟨Z2267,(R Z6677 u111 111),Z2267,Z2267⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R Z7852 u64 64) u111 111),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3586,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5338,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7127 u64 64),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u68 Z365 68),Z3794,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1157,(R (R Z4850 u14 14) u78 78),Z1157,Z1157⟩,⟨(R u53 Z1879 53),Z5542,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,(R Z7369 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4012 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1320,(R Z4975 u120 120),Z1320,Z1320⟩,⟨Z2151,(R Z5822 u109 109),Z2151,Z2151⟩,⟨(R u57 Z3012 57),(R Z7649 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z758,(R Z4482 u109 109),Z758,Z758⟩,⟨Z1499,(R (R Z5168 u109 109) u120 120),Z1499,Z1499⟩,⟨(R u46 Z2297 46),Z6889,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z777 32),(R Z4538 u120 120),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1505,(R Z5183 u120 120),Z1505,Z1505⟩,⟨(R u46 Z2349 46),Z6904,(R u46 Z2349 46),(R u46 Z2349 46)⟩⟩,⟨⟨(R u68 Z170 68),Z3595,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u65 Z1692 65),Z5373,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z7176,Z2639,Z2639⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3801,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1163,(R (R (R Z4856 u14 14) u78 78) u124 124),Z1163,Z1163⟩,⟨(R u117 Z1903 117),(R Z5559 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R Z7410 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4024 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1329,(R Z5013 u109 109),Z1329,Z1329⟩,⟨Z2176,(R (R Z5833 u109 109) u120 120),Z2176,Z2176⟩,⟨(R u121 Z3037 121),(R Z7659 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3430,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R (R Z4635 u109 109) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1551 u78 78),(R Z5217 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2408,Z6935,Z2408,Z2408⟩⟩,⟨⟨(R u65 Z218 65),Z3641,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1062 117),(R (R Z4788 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u114 Z1750 114),(R Z5408 u120 120),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2684,(R Z7201 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z428 65),Z3858,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1186,(R (R Z4874 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1995,Z5723,Z1995,Z1995⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7452 u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z639,Z4122,Z639,Z639⟩,⟨Z1366,(R Z5055 u124 124),Z1366,Z1366⟩,⟨Z2207,Z6301,Z2207,Z2207⟩,⟨Z3158,Z7713,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3498,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z911,(R (R Z4733 u14 14) u78 78),Z911,Z911⟩,⟨Z1567,Z5275,Z1567,Z1567⟩,⟨Z2425,(R Z6989 u111 111),Z2425,Z2425⟩⟩,⟨⟨Z281,Z3721,Z281,Z281⟩,⟨Z1108,(R (R (R Z4806 u14 14) u78 78) u91 91),Z1108,Z1108⟩,⟨Z1803,(R Z5462 u91 91),Z1803,Z1803⟩,⟨(R u53 Z2734 53),(R Z7262 u111 111),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z490,Z3881,Z490,Z490⟩,⟨Z1235,(R (R Z4897 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u104 Z2067 104),Z5759,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2935 121),(R Z7530 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z715,Z4246,Z715,Z715⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5090 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2240 u111 111),(R Z6521 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3246,(R Z7781 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3550,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z973 4),(R (R Z4751 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u32 Z1609 32),(R Z5313 u91 91),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u114 Z2598 114),Z7057,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨Z330,Z3753,Z330,Z330⟩,⟨Z1129,(R (R Z4825 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2756 53),Z7334,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z3986 u14 14) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1302,(R Z4949 u124 124),Z1302,Z1302⟩,⟨(R u121 Z2119 121),(R Z5798 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2979 121),(R (R Z7631 u64 64) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z739,(R (R Z4359 u91 91) u124 124),Z739,Z739⟩,⟨Z1475,Z5148,Z1475,Z1475⟩,⟨Z2273,(R Z6792 u64 64),Z2273,Z2273⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3390,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z4562,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 Z1513 32),(R Z5190 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2354 46),Z6908,(R u46 Z2354 46),(R u46 Z2354 46)⟩⟩,⟨⟨(R u68 Z174 68),Z3613,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1018,(R (R Z4774 u14 14) u78 78),Z1018,Z1018⟩,⟨(R u65 Z1703 65),Z5381,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,Z7181,Z2648,Z2648⟩⟩,⟨⟨Z387,Z3823,Z387,Z387⟩,⟨Z1169,(R (R (R Z4860 u14 14) u78 78) u109 109),Z1169,Z1169⟩,⟨Z1924,Z5570,Z1924,Z1924⟩,⟨(R u53 Z2821 53),Z7424,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1336,Z5024,Z1336,Z1336⟩,⟨(R Z2183 u110 110),Z5852,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3074 u64 64),(R Z7679 u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3446,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z885,(R Z4646 u109 109),Z885,Z885⟩,⟨(R u32 Z1555 32),(R Z5221 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2412,(R Z6943 u111 111),Z2412,Z2412⟩⟩,⟨⟨(R Z249 u14 14),Z3647,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 Z1069 117),(R (R Z4792 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1765,(R Z5415 u124 124),Z1765,Z1765⟩,⟨(R u114 Z2696 114),Z7229,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨Z440,Z3862,Z440,Z440⟩,⟨(R u32 Z1196 32),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u104 Z2004 104),(R Z5730 u109 109),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u57 Z2917 57),(R Z7467 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4173 u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1396,Z5064,Z1396,Z1396⟩,⟨Z2215,Z6449,Z2215,Z2215⟩,⟨(R Z3205 u110 110),Z7725,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3505,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z935,(R (R Z4737 u14 14) u78 78),Z935,Z935⟩,⟨Z1572,(R Z5282 u124 124),Z1572,Z1572⟩,⟨(R u46 Z2458 46),(R Z7006 u111 111),(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨Z303,Z3727,Z303,Z303⟩,⟨Z1116,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1116,Z1116⟩,⟨Z1814,(R (R Z5470 u91 91) u124 124),Z1814,Z1814⟩,⟨(R u117 Z2739 117),(R Z7290 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z505,Z3885,Z505,Z505⟩,⟨(R u57 Z1250 57),(R (R (R Z4901 u14 14) u78 78) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u104 Z2079 104) u120 120),(R Z5766 u109 109),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u121 Z2941 121),Z7568,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z719,(R Z4282 u109 109),Z719,Z719⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5094 u91 91) u109 109),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2245,Z6537,Z2245,Z2245⟩,⟨(R Z3260 u111 111),(R Z7802 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3568,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z982 4),(R (R Z4756 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u32 Z1617 32),(R (R Z5319 u91 91) u109 109),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u114 Z2602 114),Z7107,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u4 Z335 4),Z3763,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1141,(R (R Z4842 u14 14) u78 78),Z1141,Z1141⟩,⟨(R u68 Z1859 68),(R Z5502 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),Z7344,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1311,(R Z4956 u91 91),Z1311,Z1311⟩,⟨Z2136,Z5809,Z2136,Z2136⟩,⟨Z2999,Z7638,Z2999,Z2999⟩⟩,⟨⟨Z748,(R Z4366 u91 91),Z748,Z748⟩,⟨Z1484,(R Z5157 u109 109),Z1484,Z1484⟩,⟨(R Z2289 u124 124),Z6824,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z809 u96 96),(R Z4579 u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1531,Z5206,Z1531,Z1531⟩,⟨(R u46 Z2362 46),(R Z6916 u64 64),(R u46 Z2362 46),(R u46 Z2362 46)⟩⟩,⟨⟨(R u1 Z186 1),Z3617,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1038 53),(R (R Z4779 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1734,(R Z5387 u124 124),Z1734,Z1734⟩,⟨(R Z2661 u113 113),Z7190,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u1 Z402 1),Z3829,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1176,(R (R (R Z4865 u14 14) u78 78) u124 124),Z1176,Z1176⟩,⟨(R u104 Z1951 104),(R Z5585 u124 124),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2845 117),(R Z7433 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z599,(R (R (R Z4040 u14 14) u78 78) u124 124),Z599,Z599⟩,⟨Z1340,(R Z5029 u109 109),Z1340,Z1340⟩,⟨(R Z2187 u110 110),(R Z5871 u120 120),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3078 u64 64),Z7688,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3472,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z892,(R Z4713 u120 120),Z892,Z892⟩,⟨(R u32 Z1559 32),Z5233,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2416,(R Z6970 u64 64),Z2416,Z2416⟩⟩,⟨⟨(R Z254 u14 14),Z3675,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1088,(R (R Z4797 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1787,(R (R Z5423 u91 91) u109 109),Z1787,Z1787⟩,⟨(R u53 Z2723 53),Z7239,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3868,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1205,(R (R Z4884 u14 14) u78 78),Z1205,Z1205⟩,⟨(R u104 Z2013 104),Z5745,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u57 Z2922 57),(R Z7486 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z707,(R Z4194 u91 91),Z707,Z707⟩,⟨(R u32 Z1401 32),(R Z5070 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2224,Z6459,Z2224,Z2224⟩,⟨(R Z3209 u110 110),(R Z7740 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3531,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z942,(R (R Z4742 u14 14) u78 78),Z942,Z942⟩,⟨Z1599,(R (R Z5289 u109 109) u124 124),Z1599,Z1599⟩,⟨(R u104 Z2497 104),(R Z7030 u64 64),(R u104 Z2497 104),(R u104 Z2497 104)⟩⟩,⟨⟨Z310,Z3733,Z310,Z310⟩,⟨Z1121,(R (R Z4816 u14 14) u78 78),Z1121,Z1121⟩,⟨Z1818,(R Z5476 u91 91),Z1818,Z1818⟩,⟨(R u117 Z2744 117),Z7296,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z517,(R (R Z3973 u14 14) u78 78),Z517,Z517⟩,⟨(R u121 Z1270 121),Z4912,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,(R (R Z5783 u120 120) u124 124),Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z7579,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z723,(R Z4303 u124 124),Z723,Z723⟩,⟨Z1455,(R Z5100 u91 91),Z1455,Z1455⟩,⟨Z2258,Z6561,Z2258,Z2258⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z7831 u64 64) u111 111),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3575,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5332 u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z7117 u64 64),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u4 Z346 4),Z3789,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1153,(R (R Z4847 u14 14) u78 78),Z1153,Z1153⟩,⟨(R u68 Z1864 68),(R (R Z5507 u91 91) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2787 117),(R Z7361 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4009 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1316,(R Z4964 u91 91),Z1316,Z1316⟩,⟨Z2145,(R Z5814 u124 124),Z2145,Z2145⟩,⟨(R u57 Z3003 57),Z7644,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z755 u111 111),Z4414,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1496,Z5163,Z1496,Z1496⟩,⟨(R Z2293 u124 124),(R Z6847 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4606 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5212 u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2404,Z6924,Z2404,Z2404⟩⟩,⟨⟨(R u65 Z208 65),Z3632,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1053 117),(R (R Z4783 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1743,(R Z5395 u109 109),Z1743,Z1743⟩,⟨Z2666,Z7194,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z421 65),Z3835,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1180,(R (R Z4869 u14 14) u78 78),Z1180,Z1180⟩,⟨(R u104 Z1963 104),(R Z5709 u109 109),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2857 u120 120),(R Z7441 u111 111),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4044 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1352,Z5049,Z1352,Z1352⟩,⟨Z2193,(R Z6100 u64 64),Z2193,Z2193⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7700,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3491,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z901,(R Z4722 u124 124),Z901,Z901⟩,⟨(R u32 Z1563 32),(R Z5265 u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2420,(R Z6979 u111 111),Z2420,Z2420⟩⟩,⟨⟨(R Z276 u78 78),Z3684,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1100,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1100,Z1100⟩,⟨Z1791,(R Z5430 u91 91),Z1791,Z1791⟩,⟨(R u53 Z2728 53),(R Z7247 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z476,Z3876,Z476,Z476⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z4888 u14 14) u78 78),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u104 Z2058 104),(R Z5750 u124 124),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2930 121),Z7502,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z711,Z4234,Z711,Z711⟩,⟨Z1409,(R Z5080 u109 109),Z1409,Z1409⟩,⟨(R Z2236 u111 111),(R Z6492 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3234 u64 64),(R Z7762 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3539,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z967 u91 91),(R (R (R Z4747 u14 14) u78 78) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1603 u96 96),(R Z5308 u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2503 u110 110) u111 111),Z7037,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩⟩,⟨⟨Z323,Z3739,Z323,Z323⟩,⟨Z1125,(R (R Z4821 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u4 Z1833 4),(R Z5480 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),(R Z7304 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z526,(R (R Z3977 u14 14) u78 78),Z526,Z526⟩,⟨(R Z1282 u91 91),Z4935,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2100 57),(R Z5791 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2953 57),(R Z7602 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z733,(R Z4330 u91 91),Z733,Z733⟩,⟨Z1471,Z5113,Z1471,Z1471⟩,⟨Z2268,(R Z6685 u64 64),Z2268,Z2268⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3589,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u1 Z1663 1),(R Z5355 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z7136 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z366 68),Z3795,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1158,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1158,Z1158⟩,⟨(R u53 Z1883 53),(R Z5547 u120 120),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2807 53),(R Z7380 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4016 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1322,Z4977,Z1322,Z1322⟩,⟨(R u46 Z2154 46),(R (R Z5828 u109 109) u120 120),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3013 57),Z7650,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u32 Z764 32),(R Z4498 u120 120),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1500,(R Z5170 u109 109),Z1500,Z1500⟩,⟨(R u46 Z2299 46),Z6890,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 Z778 32),(R Z4543 u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1507,(R Z5184 u124 124),Z1507,Z1507⟩,⟨(R u46 Z2350 46),Z6905,(R u46 Z2350 46),(R u46 Z2350 46)⟩⟩,⟨⟨(R u68 Z171 68),Z3596,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1013 68),(R (R Z4770 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u65 Z1694 65),Z5377,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z7177,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z377 68),Z3803,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1164,(R (R Z4857 u14 14) u78 78),Z1164,Z1164⟩,⟨(R u117 Z1907 117),(R (R Z5562 u109 109) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2818 53),Z7413,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4029 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1330,Z5019,Z1330,Z1330⟩,⟨Z2177,(R (R Z5835 u109 109) u124 124),Z2177,Z2177⟩,⟨(R u121 Z3039 121),(R Z7666 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3441,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z4636 u109 109) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5218 u91 91) u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2409,Z6936,Z2409,Z2409⟩⟩,⟨⟨(R u65 Z219 65),Z3642,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1064 117),(R (R Z4789 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u114 Z1752 114),Z5410,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R Z2689 u50 50),(R Z7226 u64 64),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u65 Z430 65),Z3859,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1187 32),(R (R Z4875 u14 14) u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z1998 u40 40),Z5724,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2885 u40 40) u64 64),Z7456,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),Z4126,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1367,(R Z5058 u91 91),Z1367,Z1367⟩,⟨Z2210,Z6309,Z2210,Z2210⟩,⟨(R Z3180 u64 64),(R Z7715 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3500,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z917,(R (R Z4734 u14 14) u78 78),Z917,Z917⟩,⟨Z1568,Z5278,Z1568,Z1568⟩,⟨Z2426,(R Z6991 u64 64),Z2426,Z2426⟩⟩,⟨⟨Z290,Z3722,Z290,Z290⟩,⟨Z1110,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1110,Z1110⟩,⟨Z1805,(R Z5463 u91 91),Z1805,Z1805⟩,⟨(R u53 Z2735 53),(R Z7264 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z491 u78 78),Z3882,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2071 104),(R Z5761 u109 109),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2937 121),(R Z7560 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z716,Z4250,Z716,Z716⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5091 u91 91),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R Z2241 u111 111),(R Z6529 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3255,(R Z7788 u111 111),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3563,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z976 4),(R (R Z4752 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u32 Z1611 32),(R Z5316 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u114 Z2599 114),Z7070,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z332,Z3756,Z332,Z332⟩,⟨Z1134,(R (R Z4839 u14 14) u78 78),Z1134,Z1134⟩,⟨(R u68 Z1853 68),(R (R Z5486 u91 91) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),(R Z7340 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z3988 u14 14) u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1305,Z4950,Z1305,Z1305⟩,⟨(R u121 Z2123 121),Z5800,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u114 Z2980 114) 121),(R Z7632 u64 64),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨Z742,(R Z4361 u91 91),Z742,Z742⟩,⟨Z1476,Z5152,Z1476,Z1476⟩,⟨Z2275,(R Z6805 u64 64),Z2275,Z2275⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3412,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z806 u78 78),(R Z4573 u120 120),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u32 Z1515 32),Z5192,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 Z2356 46),Z6909,(R u46 Z2356 46),(R u46 Z2356 46)⟩⟩,⟨⟨Z175,Z3614,Z175,Z175⟩,⟨Z1023,(R (R Z4775 u14 14) u78 78),Z1023,Z1023⟩,⟨(R Z1706 u113 113),(R Z5382 u109 109),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2649,Z7183,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z389 1),Z3826,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1172,(R (R Z4861 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u46 Z1942 46),Z5579,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2822 53),Z7425,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4035 u14 14) u78 78) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1337,(R Z5025 u120 120),Z1337,Z1337⟩,⟨(R Z2184 u110 110),(R Z5864 u120 120),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3075 u64 64),(R Z7681 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u50 50),Z4666,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u32 Z1556 32),Z5225,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2413,Z6944,Z2413,Z2413⟩⟩,⟨⟨(R Z250 u14 14),Z3649,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1070,(R (R Z4794 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1770,(R Z5416 u124 124),Z1770,Z1770⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7235 u111 111),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z450,Z3863,Z450,Z450⟩,⟨(R u32 Z1197 32),(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u104 Z2007 104),(R Z5731 u109 109),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u57 Z2918 57),(R Z7473 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4174 u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1398,(R Z5065 u109 109),Z1398,Z1398⟩,⟨Z2217,Z6453,Z2217,Z2217⟩,⟨Z3206,(R Z7726 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3506,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z938,(R (R Z4739 u14 14) u78 78),Z938,Z938⟩,⟨Z1593,Z5283,Z1593,Z1593⟩,⟨Z2461,(R Z7008 u64 64),Z2461,Z2461⟩⟩,⟨⟨Z304,Z3729,Z304,Z304⟩,⟨Z1117,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1117,Z1117⟩,⟨Z1815,(R Z5471 u91 91),Z1815,Z1815⟩,⟨(R u117 Z2740 117),(R (R Z7291 u64 64) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,⟨(R u57 Z1253 57),(R (R (R Z4902 u14 14) u78 78) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z5770 u120 120),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u121 Z2944 121),Z7569,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z720,(R Z4297 u120 120),Z720,Z720⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5097 u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2248,Z6541,Z2248,Z2248⟩,⟨(R Z3261 u111 111),(R Z7811 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3570,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z984 4),(R (R Z4757 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u32 Z1618 32),(R Z5325 u91 91),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u114 Z2605 114),Z7108,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u4 Z339 4),Z3784,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1146,(R (R Z4844 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u68 Z1860 68),(R (R Z5504 u91 91) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7348,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z3994 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1312,(R Z4957 u91 91),Z1312,Z1312⟩,⟨(R u46 Z2137 46),Z5810,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z3000 57),(R Z7640 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z752,Z4382,Z752,Z752⟩,⟨Z1485,Z5158,Z1485,Z1485⟩,⟨Z2290,(R Z6828 u64 64),Z2290,Z2290⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3418,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z810 u78 78) u96 96),Z4582,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1533,(R Z5208 u91 91),Z1533,Z1533⟩,⟨(R u46 Z2365 46),Z6917,(R u46 Z2365 46),(R u46 Z2365 46)⟩⟩,⟨⟨(R u65 Z202 65),Z3619,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1039 53),(R (R (R Z4780 u14 14) u78 78) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1735 u50 50),(R Z5392 u109 109),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2662 u113 113),Z7191,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u1 Z404 1),Z3830,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1177,(R (R Z4866 u14 14) u78 78),Z1177,Z1177⟩,⟨(R u104 Z1954 104),(R Z5668 u120 120),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2846 117),Z7434,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z615,(R (R Z4041 u14 14) u78 78),Z615,Z615⟩,⟨Z1346,(R (R Z5032 u109 109) u120 120),Z1346,Z1346⟩,⟨(R Z2188 u110 110),Z5914,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7692,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3473,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z895,(R Z4714 u120 120),Z895,Z895⟩,⟨(R u32 Z1560 32),Z5234,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2417,Z6971,Z2417,Z2417⟩⟩,⟨⟨Z264,Z3680,Z264,Z264⟩,⟨Z1090,(R (R Z4798 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1788,(R (R Z5427 u91 91) u120 120),Z1788,Z1788⟩,⟨(R u53 Z2724 53),Z7241,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z464,Z3873,Z464,Z464⟩,⟨Z1209,(R (R (R Z4885 u14 14) u78 78) u120 120),Z1209,Z1209⟩,⟨Z2022,Z5746,Z2022,Z2022⟩,⟨(R u57 Z2927 57),(R (R Z7487 u64 64) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z708,Z4206,Z708,Z708⟩,⟨Z1404,Z5071,Z1404,Z1404⟩,⟨Z2225,(R Z6481 u111 111),Z2225,Z2225⟩,⟨Z3211,(R Z7747 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3534,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z956,(R (R (R Z4743 u14 14) u78 78) u109 109),Z956,Z956⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5290 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u104 Z2498 104),(R Z7034 u111 111),(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z315,Z3735,Z315,Z315⟩,⟨Z1122,(R (R Z4817 u14 14) u78 78),Z1122,Z1122⟩,⟨(R u4 Z1822 4),(R (R Z5477 u91 91) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z7298,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z518,(R (R Z3974 u14 14) u78 78),Z518,Z518⟩,⟨(R u121 Z1271 121),(R Z4918 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),(R Z5784 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2949 57),(R Z7587 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z724,Z4305,Z724,Z724⟩,⟨Z1464,Z5108,Z1464,Z1464⟩,⟨Z2264,(R Z6565 u64 64),Z2264,Z2264⟩,⟨(R (R Z3313 u96 96) u124 124),(R (R Z7847 u64 64) u111 111),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3577,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z990 4),(R (R Z4761 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5333,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7119,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u4 Z351 4),Z3792,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1154,(R (R Z4848 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1871,(R Z5528 u120 120),Z1871,Z1871⟩,⟨(R u117 Z2788 117),Z7365,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4010 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1317,(R Z4965 u91 91),Z1317,Z1317⟩,⟨(R u46 Z2147 46),(R (R Z5819 u109 109) u120 120),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3010 57),Z7645,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z756 u111 111),Z4418,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1497,(R Z5165 u109 109),Z1497,Z1497⟩,⟨(R Z2294 u124 124),(R (R Z6882 u64 64) u111 111),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4609 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1548 u96 96),(R Z5213 u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2405,(R Z6929 u111 111),Z2405,Z2405⟩⟩,⟨⟨(R u65 Z212 65),Z3633,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u114 Z1744 114),(R Z5396 u109 109),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2671,Z7197,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z422 65),Z3837,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1181,(R (R Z4871 u14 14) u78 78),Z1181,Z1181⟩,⟨(R u104 Z1966 104),(R Z5713 u120 120),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7443 u64 64),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R Z622 u14 14),(R (R Z4048 u14 14) u78 78),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1358,(R Z5052 u120 120),Z1358,Z1358⟩,⟨Z2194,Z6129,Z2194,Z2194⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7702 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3493,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u114 Z903 114),(R Z4726 u124 124),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1564,Z5270,Z1564,Z1564⟩,⟨Z2421,(R Z6981 u64 64),Z2421,Z2421⟩⟩,⟨⟨Z277,Z3686,Z277,Z277⟩,⟨Z1104,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1104,Z1104⟩,⟨Z1797,(R Z5454 u91 91),Z1797,Z1797⟩,⟨(R u53 Z2729 53),(R Z7254 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z482,Z3877,Z482,Z482⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z4894 u14 14) u78 78) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u104 Z2060 104),Z5756,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u121 Z2931 121),(R Z7511 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z712,(R Z4238 u120 120),Z712,Z712⟩,⟨(R u32 Z1412 32),(R Z5084 u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2237 u111 111),Z6493,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3235 u64 64),(R (R Z7767 u64 64) u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3540,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z968 u91 91),(R (R (R Z4748 u14 14) u78 78) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5309 u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7038,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z327,Z3741,Z327,Z327⟩,⟨Z1126,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1126,Z1126⟩,⟨(R u4 Z1834 4),(R (R Z5481 u91 91) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7306 u64 64),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z532,(R (R Z3980 u14 14) u78 78),Z532,Z532⟩,⟨Z1288,Z4936,Z1288,Z1288⟩,⟨(R u57 Z2102 57),(R (R Z5792 u109 109) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2956 57),(R Z7604 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z734,(R (R Z4338 u91 91) u109 109),Z734,Z734⟩,⟨Z1472,(R Z5134 u120 120),Z1472,Z1472⟩,⟨Z2269,(R (R Z6705 u64 64) u111 111),Z2269,Z2269⟩,Z3317⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3591,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1006 68),(R (R Z4766 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u1 Z1672 1),(R Z5359 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,(R Z7151 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3797,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1160,(R (R Z4852 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u53 Z1885 53),(R Z5548 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2808 53),(R Z7389 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1325,Z5003,Z1325,Z1325⟩,⟨Z2164,(R (R Z5829 u109 109) u124 124),Z2164,Z2164⟩,⟨(R u57 Z3014 57),(R Z7651 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u32 Z766 32),(R Z4502 u124 124),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u32 Z1501 32),(R Z5171 u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2302 46),(R Z6900 u64 64),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z780 u14 14),Z4554,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1509,Z5185,Z1509,Z1509⟩,⟨(R u46 Z2351 46),Z6906,(R u46 Z2351 46),(R u46 Z2351 46)⟩⟩,⟨⟨(R u68 Z172 68),Z3601,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1015 68),(R (R Z4772 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u65 Z1698 65),(R Z5378 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z7179,Z2646,Z2646⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3806,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1165,(R (R Z4858 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u117 Z1909 117),(R Z5564 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2819 53),(R Z7422 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4032 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1331,(R Z5021 u109 109),Z1331,Z1331⟩,⟨Z2178,(R Z5837 u109 109),Z2178,Z2178⟩,⟨Z3072,Z7668,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3443,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z859 u113 113),(R (R Z4638 u109 109) u124 124),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1553,(R (R Z5219 u91 91) u124 124),Z1553,Z1553⟩,⟨Z2410,Z6937,Z2410,Z2410⟩⟩,⟨⟨Z225,Z3644,Z225,Z225⟩,⟨(R u117 Z1065 117),(R (R Z4790 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u114 Z1755 114),(R Z5413 u120 120),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2690 u50 50),Z7227,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u65 Z431 65),Z3860,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1190 32),(R (R (R Z4876 u14 14) u78 78) u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2000 u40 40),(R (R Z5728 u109 109) u120 120),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u57 Z2914 57),(R Z7458 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4142,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1394,Z5061,Z1394,Z1394⟩,⟨Z2212,Z6361,Z2212,Z2212⟩,⟨Z3197,(R Z7717 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3501,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z926,(R (R Z4735 u14 14) u78 78),Z926,Z926⟩,⟨Z1569,Z5280,Z1569,Z1569⟩,⟨Z2454,(R Z6998 u111 111),Z2454,Z2454⟩⟩,⟨⟨Z301,Z3725,Z301,Z301⟩,⟨Z1113,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),Z1113,Z1113⟩,⟨Z1808,(R Z5468 u91 91),Z1808,Z1808⟩,⟨(R u53 Z2736 53),(R Z7284 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z492 u78 78),Z3883,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u57 Z1242 57),(R (R (R Z4899 u14 14) u78 78) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u104 Z2077 104) u120 120),(R Z5763 u109 109),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u121 Z2938 121),(R (R Z7565 u64 64) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z717,(R Z4254 u91 91),Z717,Z717⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5092 u91 91),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2242,(R Z6531 u64 64),Z2242,Z2242⟩,⟨(R Z3258 u111 111),(R Z7790 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3564,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z978 4),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u32 Z1612 32),(R Z5317 u91 91),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u114 Z2600 114),Z7071,(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨Z333,Z3757,Z333,Z333⟩,⟨Z1135,(R (R Z4840 u14 14) u78 78),Z1135,Z1135⟩,⟨(R u68 Z1854 68),(R (R Z5500 u91 91) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),(R Z7342 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z3990 u14 14) u78 78) u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1308,(R Z4954 u91 91),Z1308,Z1308⟩,⟨(R u121 Z2125 121),(R Z5807 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7633,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨Z743,(R Z4362 u91 91),Z743,Z743⟩,⟨Z1479,(R Z5153 u120 120),Z1479,Z1479⟩,⟨Z2279,(R Z6817 u64 64),Z2279,Z2279⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3413,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z4574 u120 120),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1518,Z5198,Z1518,Z1518⟩,⟨(R u46 Z2359 46),(R Z6914 u111 111),(R u46 Z2359 46),(R u46 Z2359 46)⟩⟩,⟨⟨(R u1 Z176 1),Z3615,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1027 53),(R (R (R Z4776 u14 14) u78 78) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1712,Z5385,Z1712,Z1712⟩,⟨Z2659,(R Z7185 u111 111),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z392 1),Z3827,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1174,(R (R Z4863 u14 14) u78 78),Z1174,Z1174⟩,⟨(R u46 Z1944 46),(R Z5582 u120 120),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u117 Z2843 117),Z7429,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1338,(R Z5026 u124 124),Z1338,Z1338⟩,⟨(R Z2185 u110 110),(R Z5866 u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3076,(R (R Z7686 u64 64) u111 111),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3470,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z888 u50 50),(R Z4694 u120 120),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u32 Z1557 32),(R Z5231 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2414,(R Z6945 u64 64),Z2414,Z2414⟩⟩,⟨⟨Z251,Z3651,Z251,Z251⟩,⟨Z1076,(R (R (R Z4795 u14 14) u78 78) u120 120),Z1076,Z1076⟩,⟨Z1771,Z5417,Z1771,Z1771⟩,⟨(R u53 Z2721 53),(R Z7237 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z456,Z3864,Z456,Z456⟩,⟨(R u32 Z1200 32),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u104 Z2009 104),(R Z5734 u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u57 Z2920 57),(R Z7480 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z705,Z4182,Z705,Z705⟩,⟨(R u32 Z1399 32),Z5066,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2219,Z6456,Z2219,Z2219⟩,⟨(R Z3207 u110 110),(R (R Z7731 u64 64) u111 111),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3527,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z940,(R (R Z4740 u14 14) u78 78),Z940,Z940⟩,⟨Z1594,(R Z5287 u109 109),Z1594,Z1594⟩,⟨(R u46 Z2467 46),(R Z7015 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨Z306,Z3730,Z306,Z306⟩,⟨Z1118,(R (R Z4814 u14 14) u78 78),Z1118,Z1118⟩,⟨Z1816,(R (R Z5473 u91 91) u109 109),Z1816,Z1816⟩,⟨(R u117 Z2741 117),(R Z7292 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z514,Z3935,Z514,Z514⟩,⟨(R u57 Z1254 57),(R (R Z4903 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5779 u120 120),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7575 u111 111),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨Z721,(R Z4298 u120 120),Z721,Z721⟩,⟨Z1447,(R (R Z5098 u91 91) u120 120),Z1447,Z1447⟩,⟨Z2254,Z6549,Z2254,Z2254⟩,⟨(R Z3263 u111 111),(R (R Z7816 u64 64) u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3572,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z986 4),(R (R Z4758 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u32 Z1620 32),(R Z5326 u91 91),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u114 Z2606 114),Z7109,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R u4 Z340 4),Z3786,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1150,(R (R (R Z4845 u14 14) u78 78) u120 120),Z1150,Z1150⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z5505 u91 91) u120 120),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7350 u111 111),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z3996 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1313,(R (R Z4958 u91 91) u109 109),Z1313,Z1313⟩,⟨Z2140,(R (R Z5811 u120 120) u124 124),Z2140,Z2140⟩,⟨(R u57 Z3001 57),(R Z7642 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4390 u109 109),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1487,(R Z5161 u120 120),Z1487,Z1487⟩,⟨(R Z2291 u124 124),(R Z6836 u111 111),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z4583,Z811,Z811⟩,⟨Z1535,(R Z5210 u91 91),Z1535,Z1535⟩,⟨Z2402,Z6920,Z2402,Z2402⟩⟩,⟨⟨(R u65 Z206 65),Z3620,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1736 u50 50),(R (R Z5393 u109 109) u120 120),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2663 u113 113),Z7192,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u65 Z415 65),Z3832,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1178,(R (R Z4867 u14 14) u78 78),Z1178,Z1178⟩,⟨Z1957,(R Z5682 u109 109),Z1957,Z1957⟩,⟨(R u117 Z2847 117),Z7435,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z618,(R (R Z4042 u14 14) u78 78),Z618,Z618⟩,⟨Z1347,(R Z5034 u109 109),Z1347,Z1347⟩,⟨Z2189,Z5989,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7694 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3488,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u114 Z897 114),(R Z4715 u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u32 Z1561 32),(R Z5254 u120 120),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2418,Z6972,Z2418,Z2418⟩⟩,⟨⟨Z270,Z3682,Z270,Z270⟩,⟨Z1093,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1093,Z1093⟩,⟨Z1789,(R (R Z5428 u91 91) u124 124),Z1789,Z1789⟩,⟨(R u53 Z2725 53),Z7243,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3874,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1211,(R (R (R Z4886 u14 14) u78 78) u124 124),Z1211,Z1211⟩,⟨(R Z2029 u111 111),(R Z5748 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2928 57),(R Z7488 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z709,Z4210,Z709,Z709⟩,⟨(R u32 Z1405 32),(R Z5073 u91 91),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2230,(R Z6489 u64 64),Z2230,Z2230⟩,⟨(R Z3232 u64 64),(R Z7753 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3536,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z964 u91 91),(R (R Z4744 u14 14) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5294 u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2499,(R (R Z7035 u64 64) u111 111),Z2499,Z2499⟩⟩,⟨⟨Z321,Z3737,Z321,Z321⟩,⟨Z1123,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1123,Z1123⟩,⟨(R u4 Z1827 4),(R (R Z5478 u91 91) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2749 117),Z7299,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z520,(R (R Z3975 u14 14) u78 78),Z520,Z520⟩,⟨(R u121 Z1279 121),Z4919,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z5786 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2950 57),(R Z7594 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z725,Z4306,Z725,Z725⟩,⟨Z1469,(R Z5111 u120 120),Z1469,Z1469⟩,⟨Z2266,(R Z6568 u64 64),Z2266,Z2266⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7848 u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3579,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z999 68),(R (R Z4763 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5336 u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7125 u111 111),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u68 Z361 68),Z3793,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1156,(R (R Z4849 u14 14) u78 78),Z1156,Z1156⟩,⟨(R u53 Z1874 53),Z5540,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2789 117),(R Z7367 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4011 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1319,Z4967,Z1319,Z1319⟩,⟨(R u46 Z2149 46),(R Z5821 u109 109),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3011 57),Z7647,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z757 u111 111),Z4478,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1498,(R Z5167 u109 109),Z1498,Z1498⟩,⟨(R u46 Z2296 46),Z6885,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3427,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R (R Z4633 u109 109) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5214 u91 91) u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2406,(R Z6931 u64 64),Z2406,Z2406⟩⟩,⟨⟨(R u65 Z213 65),Z3637,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1058 117),(R (R Z4785 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u114 Z1746 114),(R Z5399 u120 120),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2672,(R Z7199 u111 111),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z424 65),Z3841,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1182,Z1182⟩,⟨(R Z1975 u110 110),(R Z5717 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2881 u64 64),Z7448,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z623 u14 14),Z4082,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1363,(R Z5053 u120 120),Z1363,Z1363⟩,⟨Z2196,Z6193,Z2196,Z2196⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7704 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3495,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u114 Z905 114),(R Z4727 u124 124),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1565,(R Z5273 u120 120),Z1565,Z1565⟩,⟨Z2423,Z6983,Z2423,Z2423⟩⟩,⟨⟨(R Z279 u78 78),Z3716,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1105,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1105,Z1105⟩,⟨Z1799,(R (R Z5456 u91 91) u109 109),Z1799,Z1799⟩,⟨(R u53 Z2731 53),(R Z7256 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3879,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z4895 u14 14) u78 78) u124 124),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u104 Z2061 104),(R Z5757 u120 120),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2933 121),Z7513,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z713,(R Z4242 u124 124),Z713,Z713⟩,⟨(R u32 Z1413 32),(R Z5085 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2238 u111 111),Z6497,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3237,(R Z7768 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3543,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R Z969 u91 91),(R (R Z4749 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u32 Z1607 32),(R Z5310 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7042,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z328,Z3750,Z328,Z328⟩,⟨Z1127,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1127,Z1127⟩,⟨(R u4 Z1838 4),(R (R Z5483 u91 91) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2753,(R Z7331 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z3982 u14 14) u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1296,(R Z4937 u91 91),Z1296,Z1296⟩,⟨(R u121 Z2112 121),(R Z5794 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z7624 u111 111),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨Z736,(R (R Z4354 u91 91) u120 120),Z736,Z736⟩,⟨Z1473,(R Z5144 u120 120),Z1473,Z1473⟩,⟨Z2270,(R Z6730 u64 64),Z2270,Z2270⟩,Z3319⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3593,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1008 68),(R (R Z4767 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1680,(R Z5369 u120 120),Z1680,Z1680⟩,⟨Z2634,(R Z7164 u111 111),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z371 68),Z3799,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1161,(R (R Z4854 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u53 Z1887 53),(R Z5555 u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2809 53),(R (R Z7396 u64 64) u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1326,(R Z5004 u109 109),Z1326,Z1326⟩,⟨Z2166,(R Z5830 u109 109),Z2166,Z2166⟩,⟨(R u57 Z3015 57),Z7655,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z767,Z4506,Z767,Z767⟩,⟨(R u32 Z1502 32),(R Z5174 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u46 Z2304 46),Z6901,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39881 ok39881)
