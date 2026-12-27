import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s29793 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 8191147092427720228900) (lf 90117)) (node (lf 12416524453) (lf 16912449590) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465414) (lf 138546787516470) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735087) (lf 82472767504396) (lf 8523735087) (lf 8523735087))) (node (node (lf 2885787659) (lf 17046741118) (lf 104466221613116) (lf 2885787659)) (node (lf 12550840499) (lf 139653010145376) (lf 12550840499) (lf 12550840499)) (node (lf 16443416725) (lf 9298122896727891165262) (lf 16443416725) (lf 16443416725)) (node (lf 8523800679) (lf 7231844330904412749838) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 1144016568860000314) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 9372062976718496792620) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701903) (lf 1022401787203895308) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260681) (lf 8560117993903508357140) (lf 3260681) (lf 3260681))) (node (node (lf 4228079639) (lf 126452763590758) (lf 4228079639) (lf 4228079639)) (node (lf 918844288368394372) (lf 7527109350565335220276) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454227529) (lf 1022439171941974048) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211591) (lf 8191291199919214952470) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138823) (lf 11543814188) (lf 8560181053094384680996) (lf 1138823)) (node (lf 1417261) (lf 117661435084876) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 954865383100809274) (lf 131405532684431) (lf 131405532684431)) (node (lf 958515) (lf 8560036924712169029644) (lf 958515) (lf 958515))) (node (node (lf 112709673787531) (lf 112159112134702) (lf 114362363281476) (lf 112709673787531)) (node (lf 103915996995749) (lf 837764092583591980) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976533143) (lf 1008922871206723668) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264583224) (lf 8560081961807954444302) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1677910035) (lf 113258758176846) (lf 1677910035) (lf 1677910035)) (node (lf 139100906021045) (lf 7516635182) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579599) (lf 1022408384407977998) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162391) (lf 6493947550754970746902) (lf 3162391) (lf 3162391))) (node (node (lf 15100813465) (lf 117659287601196) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489772093574) (lf 9371900851529957670964) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1007725) (lf 1044959919260631078) (lf 1007725) (lf 1007725)) (node (lf 3490135) (lf 8191093043734633545754) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1155205) (lf 13691314252) (lf 8191210143922015158310) (lf 1155205)) (node (lf 6936768500368374268044) (lf 136353267253326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418129) (lf 8486430127586663841868) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023635) (lf 122055186694156) (lf 2023635) (lf 2023635))) (node (node (lf 1140973581) (lf 927840488345157684) (lf 1140973581) (lf 1140973581)) (node (lf 31339772698647) (lf 7527109346167288709164) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711950537) (lf 117654455795798) (lf 16711950537) (lf 16711950537)) (node (lf 2089211) (lf 8560181040999756775438) (lf 2089211) (lf 2089211))) (node (node (lf 3825410069) (lf 117656670388310) (lf 3825410069) (lf 3825410069)) (node (lf 8523341879) (lf 112157702848558) (lf 8523341879) (lf 8523341879)) (node (lf 123709957996704) (lf 1022425976996937748) (lf 123709957996704) (lf 123709957996704)) (node (lf 3457327) (lf 8560009908611962896406) (lf 3457327) (lf 3457327))) (node (node (lf 99517413531813) (lf 737326) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638077641) (lf 1008908577555300406) (lf 15638077641) (lf 15638077641)) (node (lf 2056431) (lf 15235268670) (lf 2056431) (lf 2056431)) (node (lf 3408231) (lf 104463939911706) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1384583) (lf 1106020) (lf 104465416306736) (lf 1384583)) (node (lf 91277957943849737030778894) (lf 14362214486) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107603027) (lf 1008918474234003532) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 7674521152677973508110) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026940557) (lf 126452763508790) (lf 14026940557) (lf 14026940557)) (node (lf 12416622761) (lf 927836088755142700) (lf 12416622761) (lf 12416622761)) (node (lf 6510305357) (lf 139646433263706) (lf 6510305357) (lf 6510305357)) (node (lf 140204310257855) (lf 6789122476433113088020) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403070090) (lf 123154362826848) (lf 10403070090) (lf 10403070090)) (node (lf 104466222547104) (lf 7516930094) (lf 104466222547104) (lf 104466222547104)) (node (lf 108203214782563297027211302) (lf 16845553686) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309881) (lf 8560117995003019984918) (lf 3309881) (lf 3309881))) (node (node (lf 1384489) (lf 12080414772) (lf 1384489) (lf 1384489)) (node (lf 5167947789) (lf 116554273030198) (lf 5167947789) (lf 5167947789)) (node (lf 7315693613) (lf 5903597691702104670220) (lf 7315693613) (lf 7315693613)) (node (lf 3482023) (lf 103364830920736) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155655) (lf 3416479) (lf 7010591500505180471332) (lf 155655)) (node (lf 15637881001) (lf 116560715481146) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644899552838074382) (lf 7896125300132025040954) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718415) (lf 6125039685380314759180) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476770955) (lf 94566925910060) (lf 122058407919676) (lf 11476770955)) (node (lf 12550824083) (lf 16912449636) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248672326) (lf 113257214591054) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986798647) (lf 6936714440123032567822) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 963882479369502796) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 98962086723630) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 1022413881831981068) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 8191210134026410508308) (lf 3195149) (lf 3195149))) (node (node (lf 6375858203) (lf 1135033558861054054) (lf 6375858203) (lf 6375858203)) (node (lf 1630279) (lf 8264979113515059462196) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 1022408385884373028) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359055) (lf 122055857782806) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1204363) (lf 12080021509) (lf 127554355527716) (lf 1204363)) (node (lf 33538124849165) (lf 126457528238156) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781587041621250719886) (lf 9298122885732774887482) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1007667) (lf 7674638245168773726220) (lf 1007667) (lf 1007667))) (node (node (lf 918813498284261508) (lf 8926216238) (lf 114362497499206) (lf 918813498284261508)) (node (lf 103916265447573) (lf 7527082324569524437036) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150857) (lf 1008922872280514644) (lf 14430150857) (lf 14430150857)) (node (lf 136905775456441) (lf 101164599672846) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838921751) (lf 1144027563976278094) (lf 5838921751) (lf 5838921751)) (node (lf 16980091053) (lf 963872580610506798) (lf 16980091053) (lf 16980091053)) (node (lf 1144037465621446862) (lf 1022431474152505358) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3211553) (lf 7231817313704694988822) (lf 3211553) (lf 3211553))) (node (node (lf 2617548835) (lf 126455380754476) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 8486511179185817124916) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 1022431476434206768) (lf 909387) (lf 909387)) (node (lf 3473755) (lf 7010555466210603302938) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 14227767301) (lf 122056931524646) (lf 1105927)) (node (lf 8707709974640019669132) (lf 14227816532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573325) (lf 954875277229064268) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056371) (lf 5903624714399380570126) (lf 2056371) (lf 2056371))) (node (node (lf 2214731789) (lf 98962086723591) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407855654) (lf 8264979109117012951084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117015867253227672) (lf 1008923970986836054) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 139105000128748) (lf 8560289127390813863950) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12416393367) (lf 1135024762768031830) (lf 12416393367) (lf 12416393367)) (node (lf 12819341497) (lf 1117005965339246638) (lf 12819341497) (lf 12819341497)) (node (lf 1892579) (lf 15234924564) (lf 1892579) (lf 1892579)) (node (lf 3309873) (lf 8191093041535610290198) (lf 3309873) (lf 3309873))) (node (node (lf 810742502000967812) (lf 917550) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6107537483) (lf 112156226453558) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 1022439174492110918) (lf 1859755) (lf 1859755)) (node (lf 3539303) (lf 8560289133987883630618) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1384581) (lf 917509) (lf 114361021104176) (lf 1384581)) (node (lf 62125695688721) (lf 15033172058) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430150867) (lf 112157703045196) (lf 14430150867) (lf 14430150867)) (node (lf 16980582645) (lf 5903651735997144842254) (lf 16980582645) (lf 16980582645))) (node (node (lf 7674638256168252850316) (lf 138547391594550) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622825) (lf 9371900847131911159852) (lf 16711622825) (lf 16711622825)) (node (lf 8389353549) (lf 139646433362010) (lf 8389353549) (lf 8389353549)) (node (lf 1148555360443547838) (lf 6789140490831622602772) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 102264984453258) (lf 123154362925152) (lf 102264984453258) (lf 102264984453258)) (node (lf 13356277955) (lf 1135030259721961518) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 1022418280818081818) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473723) (lf 103364159832086) (lf 3473723) (lf 3473723))) (node (node (lf 7046766631) (lf 139650057355316) (lf 7046766631) (lf 7046766631)) (node (lf 1062963875027697860) (lf 1135023662652096566) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16980484301) (lf 78074720927756) (lf 16980484301) (lf 16980484301)) (node (lf 3391859) (lf 107762877497376) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548875) (lf 3359103) (lf 7231970443788607258660) (lf 548875)) (node (lf 3154468899) (lf 12483067962) (lf 3154468899) (lf 3154468899)) (node (lf 114912858267791) (lf 918836586081779770) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454063665) (lf 8191075021639542636556) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624270987) (lf 94566926286892) (lf 114361960628286) (lf 13624270987)) (node (lf 33538930286613) (lf 138553901154406) (lf 33538930286613) (lf 33538930286613)) (node (lf 14967038163) (lf 9298167932724164952142) (lf 14967038163) (lf 14967038163)) (node (lf 16712130775) (lf 7010510423617259749390) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981059645284720644) (lf 1035940073407561804) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 68723570860085) (lf 1144013269854748718) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523604059) (lf 1022439170599796748) (lf 8523604059) (lf 8523604059)) (node (lf 3326221) (lf 8191246162823429537812) (lf 3326221) (lf 3326221))) (node (node (lf 6375858191) (lf 1135043454465704056) (lf 6375858191) (lf 6375858191)) (node (lf 98531217821735768226848774) (lf 8265060178308352278580) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355080093896) (lf 1022425978070679588) (lf 136355080093896) (lf 136355080093896)) (node (lf 3211601) (lf 6789122479731647971354) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 1089590) (lf 96768163708966) (lf 1597587)) (node (lf 103915460059301) (lf 139651667968076) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 1008908578629353530) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 8191183108030599725068) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3154255887) (lf 7516569605) (lf 127557308317776) (lf 3154255887)) (node (lf 6936804533563976614036) (lf 8264952087519248678956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950551) (lf 1144030862041186388) (lf 16711950551) (lf 16711950551)) (node (lf 16712114361) (lf 7674701296663068655630) (lf 16712114361) (lf 16712114361))) (node (node (lf 963853893275631750) (lf 1008922873689800788) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638576148527) (lf 1116994970222805038) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338081) (lf 16845488142) (lf 6510338081) (lf 6510338081)) (node (lf 3227941) (lf 8559982887014198624278) (lf 3227941) (lf 3227941))) (node (node (lf 11476983971) (lf 139649520484396) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 98963563511860) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 11812167728) (lf 614443) (lf 614443)) (node (lf 3318163) (lf 8560117997202043240474) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 14362402902) (lf 8191183127821809025072) (lf 581639)) (node (lf 34637904994343) (lf 14227996756) (lf 34637904994343) (lf 34637904994343)) (node (lf 1008921229322191048) (lf 963882477154910284) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9224480056518695862450) (lf 5682272792713718054926) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436088337) (lf 98964972896308) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 7600977387255553949740) (lf 1515577) (lf 1515577)) (node (lf 6376087635) (lf 1135024762163953750) (lf 6376087635) (lf 6376087635)) (node (lf 1139548161054703804) (lf 5903633724897170210836) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1253525) (lf 6711623685) (lf 1253525) (lf 1253525)) (node (lf 12819308705) (lf 116555749425198) (lf 12819308705) (lf 12819308705)) (node (lf 107598678076773038304280644) (lf 1022420479572934678) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522869) (lf 91269531746326) (lf 3522869) (lf 3522869))) (node (node (lf 56628540203047) (lf 12080037940) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 112157702848566) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 1044959922079203408) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3441003) (lf 8560036935707285307424) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1646737) (lf 16643981317) (lf 103366441533496) (lf 1646737)) (node (lf 11216124826914660876304) (lf 16643981402) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134419) (lf 9150621000632472748108) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 7231817309306648477710) (lf 16980549813) (lf 16980549813))) (node (node (lf 3422724115) (lf 927843786745823290) (lf 3422724115) (lf 3422724115)) (node (lf 33539064422427) (lf 1116987273641672748) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389304397) (lf 1035951066443448416) (lf 8389304397) (lf 8389304397)) (node (lf 3293443) (lf 8560027921910960783380) (lf 3293443) (lf 3293443))) (node (node (lf 6375612443) (lf 126452897726564) (lf 6375612443) (lf 6375612443)) (node (lf 14161600707) (lf 126451354222638) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 10335576090) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277117) (lf 104463671476246) (lf 3277117) (lf 3277117))) (node (node (lf 3825606697) (lf 14227767350) (lf 3825606697) (lf 3825606697)) (node (lf 1062962225558880396) (lf 123151745499190) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211047) (lf 8191020978444014092300) (lf 7584211047) (lf 7584211047)) (node (lf 3539315) (lf 122056528871456) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 104464611000356) (lf 1138821)) (node (lf 12550774955) (lf 138550948364346) (lf 12550774955) (lf 12550774955)) (node (lf 113813078204559) (lf 9298086856935755857978) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510795824) (lf 7674584201973245181964) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1155085) (lf 98964972404782) (lf 8191246189211708604484) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 17046683760) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038103) (lf 9298276019115222040654) (lf 14967038103) (lf 14967038103)) (node (lf 1144050661371723990) (lf 91268994875406) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 7822230218758660702340) (lf 1135019265344110668) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685107381) (lf 116553870131246) (lf 12685107381) (lf 12685107381)) (node (lf 8523604047) (lf 1022399588314824718) (lf 8523604047) (lf 8523604047)) (node (lf 3227925) (lf 122055723565076) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 102266124582956) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 8486430114392524308532) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129196200) (lf 1022413883576811558) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3359063) (lf 8191075029336124031002) (lf 3359063) (lf 3359063)))) (node (node (node (lf 106501) (lf 12483354682) (lf 8560118003799113007142) (lf 106501)) (node (lf 130304007577765) (lf 123159127523406) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434569) (lf 1135009369001164858) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007251) (lf 8191210129628363997196) (lf 2007251) (lf 2007251))) (node (node (lf 927820697673220230) (lf 138546786975749) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857884217955877012) (lf 954857684640120876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950549) (lf 1144030862041284692) (lf 16711950549) (lf 16711950549)) (node (lf 1040507) (lf 7305793436785970806798) (lf 1040507) (lf 1040507))) (node (node (lf 1677910037) (lf 1035944471454072916) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705583) (lf 954875276826345518) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321425) (lf 1022407285298987028) (lf 15101321425) (lf 15101321425)) (node (lf 3522861) (lf 6936696430122569564182) (lf 3522861) (lf 3522861))) (node (node (lf 88253503491431971867082756) (lf 13690830894) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399365) (lf 1116991671688364084) (lf 14027399365) (lf 14027399365)) (node (lf 2056429) (lf 12348842040) (lf 2056429) (lf 2056429)) (node (lf 3391845) (lf 103364428267546) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1630343) (lf 15033491552) (lf 8191201142220318539824) (lf 1630343)) (node (lf 91276186993368266130636814) (lf 14362034262) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1008921229322158224) (lf 112156897656908) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121131093) (lf 6936651389728249266190) (lf 8121131093) (lf 8121131093))) (node (node (lf 11879456911) (lf 102263641554998) (lf 11879456911) (lf 11879456911)) (node (lf 66524279119913) (lf 9150503889449974857772) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232909905947) (lf 1135030259721961562) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093884496544902398014) (lf 82473304375316) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269787) (lf 136348368306266) (lf 1269787) (lf 1269787)) (node (lf 12685025441) (lf 117655261069358) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076771388835266596) (lf 1022439171270885398) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522871) (lf 96767089967126) (lf 3522871) (lf 3522871))) (node (node (lf 1035920284480454790) (lf 116560312827956) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679437) (lf 1008919572671742006) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 16846143582) (lf 7584194637) (lf 7584194637)) (node (lf 3375473) (lf 96767761055776) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7379454317793767374980) (lf 16912449541) (lf 114361557975096) (lf 7379454317793767374980)) (node (lf 1466419) (lf 126458870415456) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 7896161339924160348238) (lf 14295916741) (lf 14295916741)) (node (lf 8523817079) (lf 6493974567954688507918) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 1035930177802911802) (lf 12013707411) (lf 12013707411)) (node (lf 94905178115550791936065562) (lf 9298167914032467279916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701915) (lf 124808529403984) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 6936768486617095995412) (lf 3547567) (lf 3547567))) (node (node (lf 4228128783) (lf 136348502524004) (lf 4228128783) (lf 4228128783)) (node (lf 55531042086981) (lf 98962086740020) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498665) (lf 1022413883174158368) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195205) (lf 7674737329858134196246) (lf 3195205) (lf 3195205))) (node (node (lf 11879653543) (lf 819254) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 138546787336246) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 6789077436038792790028) (lf 8523735143) (lf 8523735143)) (node (lf 3424633) (lf 8560036937906308562980) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 8560081973902582349860) (lf 155653)) (node (lf 15637749925) (lf 17046683702) (lf 15637749925) (lf 15637749925)) (node (lf 100949364581849158054887438) (lf 1144050653250650166) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449731119) (lf 5903651734897633214476) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 17046757502) (lf 107764756545596) (lf 5033271307)) (node (lf 12148170915) (lf 15435874404) (lf 12148170915) (lf 12148170915)) (node (lf 1098995421161226388) (lf 9371909873022863589454) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800663) (lf 8191075022739054264334) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 927853682350473292) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 9372080991117006307372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510338127) (lf 1022405085738827788) (lf 6510338127) (lf 6510338127)) (node (lf 3293449) (lf 101165002326036) (lf 3293449) (lf 3293449))) (node (node (lf 6375563287) (lf 126452897808486) (lf 6375563287) (lf 6375563287)) (node (lf 954873085387358340) (lf 7600896326860307644468) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129454227497) (lf 1044959918857977888) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227975) (lf 8560226081394077073430) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204359) (lf 11543830572) (lf 8560226089090658467876) (lf 1204359)) (node (lf 33538393350181) (lf 13690945612) (lf 33538393350181) (lf 33538393350181)) (node (lf 131406606491791) (lf 9298113878533520130106) (lf 131406606491791) (lf 131406606491791)) (node (lf 974947) (lf 91268860657676) (lf 974947) (lf 974947))) (node (node (lf 112711552835723) (lf 113258623778862) (lf 122058944790596) (lf 112711552835723)) (node (lf 103915996995733) (lf 918828887084220460) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653068439) (lf 1035944469373599828) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466164280) (lf 96766553096206) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3691192343) (lf 113258624057422) (lf 3691192343) (lf 3691192343)) (node (lf 139100906021037) (lf 136347495350318) (lf 139100906021037) (lf 139100906021037)) (node (lf 123160269340878) (lf 1022418280012775438) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277079) (lf 6789095455934860443670) (lf 3277079) (lf 3277079))) (node (node (lf 15100813457) (lf 11543461932) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 1116991671688183860) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 15235072038) (lf 893003) (lf 893003)) (node (lf 3359067) (lf 90170288537626) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1220741) (lf 13825064965) (lf 104464745218086) (lf 1220741)) (node (lf 8707709976289488486564) (lf 138552290541646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553310987325458780586000) (lf 927853680941187148) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 127552744914956) (lf 2023603) (lf 2023603))) (node (node (lf 2214731791) (lf 954862085975212084) (lf 2214731791) (lf 2214731791)) (node (lf 34638307680295) (lf 7600896322462261133356) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950489) (lf 117655261102166) (lf 16711950489) (lf 16711950489)) (node (lf 2056379) (lf 108861181181966) (lf 2056379) (lf 2056379))) (node (node (lf 3825475609) (lf 1008923973201428566) (lf 3825475609) (lf 3825475609)) (node (lf 8523341871) (lf 1117004865827602478) (lf 8523341871) (lf 8523341871)) (node (lf 1859683) (lf 1022431474555158548) (lf 1859683) (lf 1859683)) (node (lf 3506479) (lf 87970996813846) (lf 3506479) (lf 3506479))) (node (node (lf 6641602578041397330052) (lf 15033172014) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1908937) (lf 1135009369000722486) (lf 1908937) (lf 1908937)) (node (lf 1958091) (lf 16845881406) (lf 1958091) (lf 1958091)) (node (lf 3424615) (lf 8191246166121964421146) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646727) (lf 15435874309) (lf 7674728336952530599984) (lf 1646727)) (node (lf 1450033) (lf 136353804124246) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 9298167931624653324364) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 8191029986742780477454) (lf 7852564565) (lf 7852564565))) (node (node (lf 11879587985) (lf 8926396470) (lf 11879587985) (lf 11879587985)) (node (lf 16711622837) (lf 9298086849239174463532) (lf 16711622837) (lf 16711622837)) (node (lf 8389402715) (lf 126451354222682) (lf 8389402715) (lf 8389402715)) (node (lf 140203773386943) (lf 8191075026037589147668) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12483518610) (lf 1035951068523839584) (lf 12483518610) (lf 12483518610)) (node (lf 104465954111648) (lf 138546787336238) (lf 104465954111648) (lf 104465954111648)) (node (lf 131407277777063) (lf 1022405086678351898) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359035) (lf 101165136543766) (lf 3359035) (lf 3359035))) (node (node (lf 2751782949) (lf 12080513076) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 116554944118838) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 6051171644292049518604) (lf 8389501005) (lf 8389501005)) (node (lf 3506545) (lf 8191210140623480274976) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 548871) (lf 3441021) (lf 7231952429390097743908) (lf 548871)) (node (lf 8560118009301034123428) (lf 117660227125306) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912858300559) (lf 918836584605384762) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913457) (lf 6493974566855176880140) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624254603) (lf 837764097616855084) (lf 127555966140476) (lf 13624254603)) (node (lf 837768498751226002) (lf 17046683748) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12618104422856248672278) (lf 1135020364117262414) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 8191093037137563779086) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836929063844724740) (lf 112159112249420) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227823600260169882) (lf 1008905279020367918) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087639) (lf 1022418279878557708) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 104463537258516) (lf 3244301) (lf 3244301))) (node (node (lf 4228046863) (lf 1135033558995271782) (lf 4228046863) (lf 4228046863)) (node (lf 56630687948871) (lf 837768494254080052) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205487591464) (lf 1022413883442593828) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408207) (lf 127553416003606) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1335435) (lf 12080685108) (lf 6789194543922755797030) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 13691125836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125297806) (lf 1008908577555562554) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 811091) (lf 8560081960708442816524) (lf 811091) (lf 811091))) (node (node (lf 918828891447050372) (lf 123154228576302) (lf 122059079008326) (lf 918828891447050372)) (node (lf 101716973625493) (lf 7600869300864496861228) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711868629) (lf 9298167936022699835476) (lf 16711868629) (lf 16711868629)) (node (lf 16712130745) (lf 8191201123528620867598) (lf 16712130745) (lf 16712130745))) (node (node (lf 84023517546404981246148614) (lf 963886877416013908) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 139100905971885) (lf 102260621656110) (lf 139100905971885) (lf 139100905971885)) (node (lf 139652943757518) (lf 1022439170734014478) (lf 139652943757518) (lf 139652943757518)) (node (lf 3244321) (lf 7305604289999667413014) (lf 3244321) (lf 3244321))) (node (node (lf 11208532131) (lf 11543642156) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 1008905280094470196) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 1044959919931719728) (lf 909355) (lf 909355)) (node (lf 3490139) (lf 8191147086930162090010) (lf 3490139) (lf 3490139)))) (node (node (node (lf 122887) (lf 14228168788) (lf 127554489745446) (lf 122887)) (node (lf 8707709976289488437388) (lf 123159530176596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858316945) (lf 8265096220299510841420) (lf 114912858316945) (lf 114912858316945)) (node (lf 1859795) (lf 8191020979543525720078) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 1008905281503756340) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855638) (lf 837764096207568940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117010369560772760) (lf 1008923971792142422) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1139548161054703804) (lf 122055320911886) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1253527) (lf 1144031962022789206) (lf 1253527) (lf 1253527)) (node (lf 12819341489) (lf 1144027563506122798) (lf 12819341489) (lf 12819341489)) (node (lf 1859779) (lf 1022401787874983958) (lf 1859779) (lf 1859779)) (node (lf 3375413) (lf 90170020102166) (lf 3375413) (lf 3375413))) (node (node (lf 810742502202318980) (lf 16643981358) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 6107553867) (lf 1008918473160097846) (lf 6107553867) (lf 6107553867)) (node (lf 2056395) (lf 1044959921408114758) (lf 2056395) (lf 2056395)) (node (lf 3309929) (lf 122056126218266) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1646725) (lf 1089648) (lf 122057602613296) (lf 1646725)) (node (lf 62125695672361) (lf 819290) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916739) (lf 1117004865827799116) (lf 14295916739) (lf 14295916739)) (node (lf 16712114389) (lf 6493947546356924235790) (lf 16712114389) (lf 16712114389))) (node (node (lf 1204243) (lf 138546787041287) (lf 1204243) (lf 1204243)) (node (lf 16711622809) (lf 8265105209906579554348) (lf 16711622809) (lf 16711622809)) (node (lf 6510256205) (lf 1135043453861691482) (lf 6510256205) (lf 6510256205)) (node (lf 1148555359906676926) (lf 7010501419716539875348) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 2214813719) (lf 1117015861816655968) (lf 2214813719) (lf 2214813719)) (node (lf 13624713411) (lf 126450683117614) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 1022425977399590938) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506491) (lf 7674701301061115166742) (lf 3506491) (lf 3506491))) (node (node (lf 3288670245) (lf 12482723894) (lf 3288670245) (lf 3288670245)) (node (lf 936861435992506508) (lf 117653784674358) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16980484269) (lf 5903624713299868942348) (lf 16980484269) (lf 16980484269)) (node (lf 3424627) (lf 108862389141536) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 8191201135623248773156) (lf 286739)) (node (lf 3959808043) (lf 126456320278586) (lf 3959808043) (lf 3959808043)) (node (lf 131406606508239) (lf 9371864826031473524794) (lf 131406606508239) (lf 131406606508239)) (node (lf 13577312605488510992464) (lf 87970325725196) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476885643) (lf 94566926385196) (lf 122058542137406) (lf 11476885643)) (node (lf 31339638464533) (lf 139653412798566) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134471) (lf 9371954909019137376334) (lf 14430134471) (lf 14430134471)) (node (lf 17114783975) (lf 7674593210272011567118) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136283283) (lf 112159112429644) (lf 117110136283283) (lf 117110136283283)) (node (lf 68723570860077) (lf 102258474139694) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418639) (lf 1044959917515800588) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162383) (lf 8560181044298291658772) (lf 3162383) (lf 3162383))) (node (node (lf 10551960982613844508694) (lf 11543101484) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 127007486189767) (lf 9371864822732938641460) (lf 127007486189767) (lf 127007486189767)) (node (lf 136355080093864) (lf 1022431475628900388) (lf 136355080093864) (lf 136355080093864)) (node (lf 3244369) (lf 6936696432321592819738) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 1105974) (lf 6936804525309719674918) (lf 1597603)) (node (lf 103915460059277) (lf 116562057658446) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412365) (lf 9298167921729048674362) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023669) (lf 101164465455116) (lf 2023669) (lf 2023669))) (node (node (lf 5301985295) (lf 8926396462) (lf 127558247841886) (lf 5301985295)) (node (lf 9002857885867424759972) (lf 9371756731943835041836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711868617) (lf 1035944470044786772) (lf 16711868617) (lf 16711868617)) (node (lf 16712016057) (lf 8191210130727875624974) (lf 16712016057) (lf 16712016057))) (node (node (lf 117657945956486) (lf 1008922873824018516) (lf 117657945956486) (lf 117657945956486)) (node (lf 4228341815) (lf 1135009369000722478) (lf 4228341815) (lf 4228341815)) (node (lf 53332689952801) (lf 1022399588717477908) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260709) (lf 84672461881366) (lf 3260709) (lf 3260709))) (node (node (lf 12013854883) (lf 12080021550) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 1116991671688265780) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 1022420481854636088) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490145) (lf 101165404979226) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1171591) (lf 737285) (lf 8560118009296671146032) (lf 1171591)) (node (lf 26941189316623) (lf 136353669906516) (lf 26941189316623) (lf 26941189316623)) (node (lf 8265082710607389065360) (lf 963882477960216652) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007157) (lf 5903633721598635327502) (lf 2007157) (lf 2007157))) (node (node (lf 5436219409) (lf 1135006071070359604) (lf 5436219409) (lf 5436219409)) (node (lf 66524279136309) (lf 7896125292435443646508) (lf 66524279136309) (lf 66524279136309)) (node (lf 6376087579) (lf 1144031961552912470) (lf 6376087579) (lf 6376087579)) (node (lf 2089087) (lf 6789077440436839301140) (lf 2089087) (lf 2089087))) (node (node (lf 12416458905) (lf 8926298202) (lf 12416458905) (lf 12416458905)) (node (lf 12819243169) (lf 1135023662652096558) (lf 12819243169) (lf 12819243169)) (node (lf 107598678076773038304280612) (lf 1022425977131155478) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408183) (lf 6789194535126662774806) (lf 3408183) (lf 3408183))) (node (node (lf 88859811120682653817520134) (lf 102266661453876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980235) (lf 1117004865827602486) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 15235416144) (lf 1941613) (lf 1941613)) (node (lf 3457387) (lf 91270202834976) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1384601) (lf 16644087928) (lf 8191210153817619808312) (lf 1384601)) (node (lf 11879686313) (lf 16912449626) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 9371981929517390020684) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 8191048001141289992206) (lf 16443416757) (lf 16443416757))) (node (node (lf 5570207763) (lf 954865384510095418) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665770) (lf 1135001672419590188) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1567305452923551820) (lf 123152819322976) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 3416479) (lf 90169885884436) (lf 3416479) (lf 3416479))) (node (node (lf 2214780943) (lf 8926396516) (lf 2214780943) (lf 2214780943)) (node (lf 8338874188302428700867) (lf 1117019159478976558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 15234973722) (lf 1908841) (lf 1908841)) (node (lf 3309885) (lf 7674728322658879438870) (lf 3309885) (lf 3309885))) (node (node (lf 7046832169) (lf 14362001462) (lf 7046832169) (lf 7046832169)) (node (lf 1062963875027648652) (lf 6711623734) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523751535) (lf 81373255860236) (lf 8523751535) (lf 8523751535)) (node (lf 3252619) (lf 127554087092256) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 7674728330355460833316) (lf 1204357)) (node (lf 11611234443) (lf 139650460008506) (lf 11611234443) (lf 11611234443)) (node (lf 122609439694991) (lf 7896161328929044070458) (lf 122609439694991) (lf 122609439694991)) (node (lf 974965) (lf 8191093036038052151308) (lf 974965) (lf 974965))) (node (node (lf 9887652990688889487364) (lf 8925921326) (lf 108864805060676) (lf 9887652990688889487364)) (node (lf 93091568025196665124454420) (lf 138555109113976) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16577650887) (lf 963886874530332756) (lf 16577650887) (lf 16577650887)) (node (lf 2039929) (lf 6789194530728616263694) (lf 2039929) (lf 2039929))) (node (node (lf 954862087049461892) (lf 954876379626373198) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685107373) (lf 6040240174) (lf 12685107373) (lf 12685107373)) (node (lf 123710025162959) (lf 1022401787338113038) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277077) (lf 127553281785876) (lf 3277077) (lf 3277077))) (node (node (lf 6509830169) (lf 112161729380396) (lf 6509830169) (lf 6509830169)) (node (lf 7896134315035445444742) (lf 9298086853637220974644) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136355079848104) (lf 1022424878693253158) (lf 136355079848104) (lf 136355079848104)) (node (lf 3408215) (lf 8560009910810986151962) (lf 3408215) (lf 3408215)))) (node (node (node (lf 172037) (lf 13690830853) (lf 101166210285606) (lf 172037)) (node (lf 103915728511117) (lf 13825245262) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192783) (lf 9372080998813587701818) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007219) (lf 104463000387596) (lf 2007219) (lf 2007219))) (node (node (lf 113259362508934) (lf 138547391594542) (lf 113259362508934) (lf 113259362508934)) (node (lf 9002857885867424645268) (lf 94564040228908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101239449) (lf 9298276022413756923988) (lf 15101239449) (lf 15101239449)) (node (lf 1007707) (lf 7674728318260832927758) (lf 1007707) (lf 1007707))) (node (node (lf 2214797335) (lf 116557158940756) (lf 2214797335) (lf 2214797335)) (node (lf 8523341883) (lf 112156226453550) (lf 8523341883) (lf 8523341883)) (node (lf 15101321377) (lf 1022408384810631188) (lf 15101321377) (lf 15101321377)) (node (lf 3359023) (lf 7010483406417541988374) (lf 3359023) (lf 3359023))) (node (node (lf 88255274414891845003001860) (lf 13825065006) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646789) (lf 9372080995515052818484) (lf 1646789) (lf 1646789)) (node (lf 1941707) (lf 15235219512) (lf 1941707) (lf 1941707)) (node (lf 3424613) (lf 7674701303260138422298) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760605869320014184452) (lf 819205) (lf 8560136023695180660784) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 123159664394326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1008921229187940496) (lf 112157702963276) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121131061) (lf 7010438366023221690382) (lf 8121131061) (lf 8121131061))) (node (node (lf 14026940559) (lf 116557158711350) (lf 14026940559) (lf 14026940559)) (node (lf 11511025036863824265240) (lf 9298077842039919706156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 50033349713947) (lf 1144037459110920282) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544365527102) (lf 5903651739295679725588) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3959644179) (lf 138547391594586) (lf 3959644179) (lf 3959644179)) (node (lf 12416589985) (lf 123151745499182) (lf 12416589985) (lf 12416589985)) (node (lf 57731273252903) (lf 1044959918186889238) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211577) (lf 6936804516513626652694) (lf 3211577) (lf 3211577))) (node (node (lf 1035920284480454790) (lf 117659824472116) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436448837) (lf 1117005965339246646) (lf 5436448837) (lf 5436448837)) (node (lf 7584194605) (lf 15571116136) (lf 7584194605) (lf 7584194605)) (node (lf 3408241) (lf 8191183119025716002848) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1138699) (lf 16912523388) (lf 122058139484216) (lf 1138699)) (node (lf 3691421747) (lf 15033303136) (lf 3691421747) (lf 3691421747)) (node (lf 14295916693) (lf 954876376740692046) (lf 14295916693) (lf 14295916693)) (node (lf 8121147495) (lf 6789122473134578204686) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 102263507779642) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124557991190806554) (lf 1144008871808630828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510338139) (lf 1022395190134030348) (lf 6510338139) (lf 6510338139)) (node (lf 3383707) (lf 96766955749396) (lf 3383707) (lf 3383707))) (node (node (lf 6375612431) (lf 138547391594596) (lf 6375612431) (lf 6375612431)) (node (lf 97926090784102505085681668) (lf 1035926877187260468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642343) (lf 1022418281220735008) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227973) (lf 8191246163922941165590) (lf 3227973) (lf 3227973))) (node (node (lf 12416524455) (lf 15435874358) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784527) (lf 139646433181750) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927759) (lf 7674521151578461880332) (lf 7449927759) (lf 7449927759)) (node (lf 3449251) (lf 91270471270436) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 96768029491236) (lf 548869)) (node (lf 12416589993) (lf 112162668904506) (lf 12416589993) (lf 12416589993)) (node (lf 100949364644900102929465358) (lf 7600977394952135344186) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718439) (lf 8191048000041778364428) (lf 17114718439) (lf 17114718439))) (node (node (lf 9597722763) (lf 94566925844524) (lf 108864268189756) (lf 9597722763)) (node (lf 12148170899) (lf 917604) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1008919572671840334) (lf 1761367) (lf 1761367)) (node (lf 8523800631) (lf 8560009904213916385294) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 954875280114745420) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 98959670804526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523620447) (lf 1022407284762116108) (lf 8523620447) (lf 8523620447)) (node (lf 3326217) (lf 7010609506107596963860) (lf 3326217) (lf 3326217))) (node (node (lf 4228079631) (lf 1117019160351539302) (lf 4228079631) (lf 4228079631)) (node (lf 954875284410613892) (lf 7822257255745224917044) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500738633) (lf 15235022880) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260743) (lf 114359276273686) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335431) (lf 1089582) (lf 114360215797796) (lf 1335431)) (node (lf 26941055082509) (lf 123158993305676) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 963872580879171642) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 6789194529629104635916) (lf 974931) (lf 974931))) (node (node (lf 112711552868493) (lf 116557158711342) (lf 127556503011396) (lf 112711552868493)) (node (lf 99517816152213) (lf 1008900880973807660) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 116555749474388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988130267192) (lf 7010591488410552565774) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 3691175955) (lf 113258758275150) (lf 3691175955) (lf 3691175955)) (node (lf 12685058221) (lf 138546787041326) (lf 12685058221) (lf 12685058221)) (node (lf 139653010940118) (lf 1022425976594284558) (lf 139653010940118) (lf 139653010940118)) (node (lf 3408159) (lf 6936669408524805292054) (lf 3408159) (lf 3408159))) (node (node (lf 123156108083344) (lf 123156845821996) (lf 123156108083344) (lf 123156108083344)) (node (lf 4899528773) (lf 1135006070466101300) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 1022418282294476848) (lf 892971) (lf 892971)) (node (lf 3391835) (lf 91269800181786) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1351813) (lf 13825515598) (lf 108862791794726) (lf 1351813)) (node (lf 8707655931444491223180) (lf 139651802185806) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901350691461164236816) (lf 9150512914241415659596) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056419) (lf 5534689832924518449166) (lf 2056419) (lf 2056419))) (node (node (lf 3288473615) (lf 98962086723589) (lf 3288473615) (lf 3288473615)) (node (lf 34638307581975) (lf 7822257251347178405932) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867253227720) (lf 1135024762163773526) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 14020088513050675347516) (lf 8560226076996030562318) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10268893333) (lf 1035945570965700694) (lf 10268893333) (lf 10268893333)) (node (lf 17114325179) (lf 113255738097710) (lf 17114325179) (lf 17114325179)) (node (lf 827491) (lf 1022439171136667668) (lf 827491) (lf 827491)) (node (lf 3522863) (lf 6789140491931134230550) (lf 3522863) (lf 3522863))) (node (node (lf 774711505958748292) (lf 819246) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1663051) (lf 1144016568389681206) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 15235317828) (lf 1958059) (lf 1958059)) (node (lf 3457383) (lf 8560226083593100328986) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1187973) (lf 15435874311) (lf 107763951239216) (lf 1187973)) (node (lf 62125695688749) (lf 138552827412566) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107586627) (lf 9371954907919625748556) (lf 6107586627) (lf 6107586627)) (node (lf 7852564533) (lf 8559964868217642598414) (lf 7852564533) (lf 7852564533))) (node (node (lf 14027071633) (lf 136348368306230) (lf 14027071633) (lf 14027071633)) (node (lf 136901614280873) (lf 954857686519414828) (lf 136901614280873) (lf 136901614280873)) (node (lf 6107603021) (lf 1135033558256894042) (lf 6107603021) (lf 6107603021)) (node (lf 1148555360443678942) (lf 87970862596116) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12483518602) (lf 1035951068658057312) (lf 12483518602) (lf 12483518602)) (node (lf 103366442483872) (lf 123152013983790) (lf 103366442483872) (lf 103366442483872)) (node (lf 128108608413863) (lf 1022407285701640218) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391803) (lf 7010609507207108591638) (lf 3391803) (lf 3391803))) (node (node (lf 3288670247) (lf 136351522422836) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 116555749425206) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 6493893502061884063756) (lf 8389500973) (lf 8389500973)) (node (lf 3539313) (lf 8560145022098342395936) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 155659) (lf 3473789) (lf 101166076067876) (lf 155659)) (node (lf 3154485291) (lf 12482986042) (lf 3154485291) (lf 3154485291)) (node (lf 122609573945543) (lf 8265060181606887161914) (lf 122609573945543) (lf 122609573945543)) (node (lf 62129722695729) (lf 6789122472035066576908) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403045515) (lf 918828890909671468) (lf 107764890763326) (lf 10403045515)) (node (lf 1482805) (lf 15435956326) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248573974) (lf 1144027563506221134) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114800375) (lf 8560027918612425900046) (lf 17114800375) (lf 17114800375))) (node (node (lf 10182981044251920580612) (lf 1008918475777507404) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548349) (lf 98963563118638) (lf 1548349) (lf 1548349)) (node (lf 69825364451407) (lf 1022425976460066828) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260685) (lf 7674728321559367811092) (lf 3260685) (lf 3260685))) (node (node (lf 6375530511) (lf 138546787516421) (lf 6375530511) (lf 6375530511)) (node (lf 98530627489893313900199942) (lf 9371783757939645825076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 1022418281489170468) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457359) (lf 6125039693076896153626) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597579) (lf 12080021511) (lf 8191147093527231856678) (lf 1597579)) (node (lf 97318390292645) (lf 136353133035596) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125265038) (lf 102262098313274) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 811059) (lf 96766418878476) (lf 811059) (lf 811059))) (node (node (lf 918828891648401540) (lf 8926298158) (lf 127556637229126) (lf 918828891648401540)) (node (lf 134702591025301) (lf 7822230229749414133804) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150809) (lf 116555749556308) (lf 14430150809) (lf 14430150809)) (node (lf 16712114409) (lf 8560136005003482988558) (lf 16712114409) (lf 16712114409))) (node (node (lf 83573018345606) (lf 116557158760532) (lf 83573018345606) (lf 83573018345606)) (node (lf 1135011022429913260) (lf 1008908577555300398) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1843297) (lf 1044959917650018318) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 7674539171474529533974) (lf 3277089) (lf 3277089))) (node (node (lf 11476967587) (lf 136350985551916) (lf 11476967587) (lf 11476967587)) (node (lf 7047028805) (lf 9298167918430513791028) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 11811971120) (lf 811083) (lf 811083)) (node (lf 3539291) (lf 96767358402586) (lf 3539291) (lf 3539291)))) (node (node (node (lf 188423) (lf 14227767303) (lf 6936804530807277813808) (lf 188423)) (node (lf 26941189349415) (lf 14227898452) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085573265) (lf 9298113888429124780108) (lf 123709085573265) (lf 123709085573265)) (node (lf 1859763) (lf 8559955861018387841038) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 98964972798004) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407757334) (lf 9297996777246626889772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117015867253129368) (lf 9298167937122211463254) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 139105000128700) (lf 127552879132686) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10805780629) (lf 123154228576346) (lf 10805780629) (lf 10805780629)) (node (lf 12819341473) (lf 116554273030190) (lf 12819341473) (lf 12819341473)) (node (lf 1859747) (lf 1022405086409916438) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 6936723451720333836310) (lf 3424565) (lf 3424565))) (node (node (lf 1368103) (lf 16912449582) (lf 1368103) (lf 1368103)) (node (lf 6107521091) (lf 112156897542198) (lf 6107521091) (lf 6107521091)) (node (lf 2056363) (lf 15235334214) (lf 2056363) (lf 2056363)) (node (lf 3359083) (lf 127553684439066) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1253521) (lf 917511) (lf 127555160834096) (lf 1253521)) (node (lf 11215841098488869093392) (lf 15435874394) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916691) (lf 1144026463994675276) (lf 14295916691) (lf 14295916691)) (node (lf 16712114357) (lf 6789095451536813932558) (lf 16712114357) (lf 16712114357))) (node (node (lf 1543675923) (lf 139646903238710) (lf 1543675923) (lf 1543675923)) (node (lf 1116994424494424216) (lf 1008900880974168108) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8389402709) (lf 1144050653250650202) (lf 8389402709) (lf 8389402709)) (node (lf 9408965512754617893054) (lf 7231862348601457147924) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2214813711) (lf 1135030260460388448) (lf 2214813711) (lf 2214813711)) (node (lf 14161584323) (lf 7517012014) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 1022431474957811738) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522875) (lf 8191210135125922136086) (lf 3522875) (lf 3522875))) (node (node (lf 3825541157) (lf 13690830902) (lf 3825541157) (lf 3825541157)) (node (lf 8707800064226900869260) (lf 1035945568885194806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 6051198665889813790732) (lf 15906480301) (lf 15906480301)) (node (lf 3473779) (lf 114359947362336) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548883) (lf 3408255) (lf 103365099356196) (lf 548883)) (node (lf 3154468875) (lf 12483166266) (lf 3154468875) (lf 3154468875)) (node (lf 122609573945487) (lf 8265069188806141919290) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312605488510992432) (lf 6789140486433576091660) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624369291) (lf 1116987274514333740) (lf 127556100358206) (lf 13624369291)) (node (lf 33538661720085) (lf 16643981424) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038151) (lf 9150621001731984375886) (lf 14967038151) (lf 14967038151)) (node (lf 17114783959) (lf 8191102044336818536462) (lf 17114783959) (lf 17114783959))) (node (node (lf 810731505810817156) (lf 1117004866700378188) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570810925) (lf 112155286749230) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376054863) (lf 15234859020) (lf 6376054863) (lf 6376054863)) (node (lf 3178773) (lf 8191291198819703324692) (lf 3178773) (lf 3178773))) (node (node (lf 10551960982613844508686) (lf 98967589650476) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 127007486173379) (lf 927840485325258804) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108541313192) (lf 1044959919126413348) (lf 128108541313192) (lf 128108541313192)) (node (lf 3260753) (lf 7010483408616565243930) (lf 3260753) (lf 3260753)))) (node (node (node (lf 7158066364012550996100) (lf 12482723845) (lf 7010591501604692099110) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 117661569302606) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434573) (lf 102262098395194) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056437) (lf 8191201122429109239820) (lf 2056437) (lf 2056437))) (node (node (lf 81605370723237347941498886) (lf 7516569607) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002857885867424759956) (lf 918828887084285996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868569) (lf 9298194957620464107604) (lf 16711868569) (lf 16711868569)) (node (lf 1121531563521933496) (lf 8560145012202737745934) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 117657878806662) (lf 116554944118789) (lf 117657878806662) (lf 117657878806662)) (node (lf 69823216705591) (lf 1144016568389681198) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510223393) (lf 1022401787740766228) (lf 6510223393) (lf 6510223393)) (node (lf 3309863) (lf 6493974572352735019030) (lf 3309863) (lf 3309863))) (node (node (lf 1351717) (lf 442414) (lf 1351717) (lf 1351717)) (node (lf 1646791) (lf 1035926877858742324) (lf 1646791) (lf 1646791)) (node (lf 1958125) (lf 1022425979412856888) (lf 1958125) (lf 1958125)) (node (lf 3514795) (lf 7010609509406131847194) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 1089626) (lf 101166881374256) (lf 1237127)) (node (lf 34637904994319) (lf 138552693194836) (lf 34637904994319) (lf 34637904994319)) (node (lf 941365585509941392) (lf 9150548943038434689100) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389599349) (lf 6493929531958414721038) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956877) (lf 1144013270325116980) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136297) (lf 918828888023990316) (lf 66524279136297) (lf 66524279136297)) (node (lf 6107586587) (lf 123152013983834) (lf 6107586587) (lf 6107586587)) (node (lf 14093884496544902529118) (lf 7674521155976508391444) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1319065) (lf 126452763508826) (lf 1319065) (lf 1319065)) (node (lf 12685090993) (lf 1144030862041055278) (lf 12685090993) (lf 12685090993)) (node (lf 107598382910851810972958756) (lf 1022431474689376278) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3424567) (lf 7010555464011580047382) (lf 3424567) (lf 3424567))) (node (node (lf 127004935774371) (lf 112162266251316) (lf 127004935774371) (lf 127004935774371)) (node (lf 13893198019) (lf 1144026463994478646) (lf 13893198019) (lf 13893198019)) (node (lf 7584194661) (lf 1044959923018727518) (lf 7584194661) (lf 7584194661)) (node (lf 3539307) (lf 7674638256163890004000) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1646745) (lf 16643981319) (lf 104465953177656) (lf 1646745)) (node (lf 11879686289) (lf 17046683738) (lf 11879686289) (lf 11879686289)) (node (lf 5704933445) (lf 1144026463994773580) (lf 5704933445) (lf 5704933445)) (node (lf 1135043461982617780) (lf 84671925010446) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10134659219) (lf 963872583764852794) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 1144008871808548908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 1035951067114553440) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 91269397528596) (lf 3482023) (lf 3482023))) (node (node (lf 4228128791) (lf 9060614244) (lf 4228128791) (lf 4228128791)) (node (lf 1613893) (lf 138546787516462) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 16845586458) (lf 62129454243941) (lf 62129454243941)) (node (lf 3350935) (lf 8191237156723686408214) (lf 3350935) (lf 3350935))) (node (node (lf 7046897705) (lf 737334) (lf 7046897705) (lf 7046897705)) (node (lf 1695823) (lf 126450683035702) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 5682272791614206427148) (lf 7584211023) (lf 7584211023)) (node (lf 3375481) (lf 7231871364596804927524) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 8560172045895129923620) (lf 1335429)) (node (lf 12550758563) (lf 113263388508236) (lf 12550758563) (lf 12550758563)) (node (lf 131406606491847) (lf 954865381624414266) (lf 131406606491847) (lf 131406606491847)) (node (lf 958563) (lf 8560027917512914272268) (lf 958563) (lf 958563))) (node (node (lf 9887797105876965343236) (lf 102263507337262) (lf 8191291225207982391364) (lf 9887797105876965343236)) (node (lf 101716973740197) (lf 139654620758136) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430036119) (lf 963886876006727764) (lf 14430036119) (lf 14430036119)) (node (lf 1693419988264583272) (lf 7674638246268285353998) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954862087250813060) (lf 963883578881130574) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16980091067) (lf 123151745204270) (lf 16980091067) (lf 16980091067)) (node (lf 140202833862871) (lf 1022405085873045518) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293461) (lf 5903651740395191353366) (lf 3293461) (lf 3293461))) (node (node (lf 6509830161) (lf 113261241024556) (lf 6509830161) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 954862083089530932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 1022425978204897318) (lf 909421) (lf 909421)) (node (lf 3424599) (lf 87971265249306) (lf 3424599) (lf 3424599)))) (node (node (node (lf 303109) (lf 13691297868) (lf 7010609516003201613862) (lf 303109)) (node (lf 130304007577741) (lf 126457662455886) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434513) (lf 8265069198701746569292) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056439) (lf 107761535320076) (lf 2056439) (lf 2056439))) (node (node (lf 113259295359110) (lf 138547525812270) (lf 113259295359110) (lf 113259295359110)) (node (lf 34638441930791) (lf 1008900880973873196) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711852233) (lf 9372062998708729348180) (lf 16711852233) (lf 16711852233)) (node (lf 1007675) (lf 8191237152325639897102) (lf 1007675) (lf 1007675))) (node (node (lf 3825410071) (lf 1135023663390621780) (lf 3825410071) (lf 3825410071)) (node (lf 4228309039) (lf 1008918473160097838) (lf 4228309039) (lf 4228309039)) (node (lf 123710025113761) (lf 1022418280415428628) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408175) (lf 7231844335302459260950) (lf 3408175) (lf 3408175))) (node (node (lf 88255274414894044227608580) (lf 14227767342) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15638012101) (lf 918836583665713206) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 15235252284) (lf 1941675) (lf 1941675)) (node (lf 3457381) (lf 8191210137324945391642) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1187975) (lf 1089636) (lf 103365904662576) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 14362116182) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 1135019264605634636) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 7231799294908138962958) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715085) (lf 8926216246) (lf 10805715085) (lf 10805715085)) (node (lf 94300641405253634983526424) (lf 9371864818334892130348) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825607806998102042) (lf 126450683117658) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 115457101795695841518534718) (lf 8191048004439824875540) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6107389979) (lf 138547525812314) (lf 6107389979) (lf 6107389979)) (node (lf 104466222612656) (lf 6711623726) (lf 104466222612656) (lf 104466222612656)) (node (lf 108203214782563847118798918) (lf 10067140630) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227961) (lf 7674674279463350894614) (lf 3227961) (lf 3227961))) (node (node (lf 126455112851590) (lf 12080332852) (lf 126455112851590) (lf 126455112851590)) (node (lf 44535388872717) (lf 1135020364117164086) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 16846225512) (lf 8389501029) (lf 8389501029)) (node (lf 3441009) (lf 101165807632416) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1006739467) (lf 16912449543) (lf 127555697705016) (lf 1006739467)) (node (lf 3959857203) (lf 136354475212896) (lf 3959857203) (lf 3959857203)) (node (lf 16443416773) (lf 954876378217087054) (lf 16443416773) (lf 16443416773)) (node (lf 8121147479) (lf 6936696425724523053070) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 1116994971095728186) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 1135001672419770412) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 1022398488668962828) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211529) (lf 7010591491709087449108) (lf 3211529) (lf 3211529))) (node (node (lf 6375858209) (lf 139646903238756) (lf 6375858209) (lf 6375858209)) (node (lf 117111747289283) (lf 98963563135028) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243913) (lf 1022425977802244128) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342661) (lf 8560181045397803286550) (lf 3342661) (lf 3342661))) (node (node (lf 15637749927) (lf 917558) (lf 15637749927) (lf 15637749927)) (node (lf 43435743043599) (lf 123152013983798) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927727) (lf 8191029985643268849676) (lf 7449927727) (lf 7449927727)) (node (lf 3473785) (lf 6789194542823244169252) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 6936804524210208047140) (lf 90119)) (node (lf 15637815465) (lf 113262180548666) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929432590) (lf 7822338323837052616762) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 6051252709085342334988) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 810742499852582956) (lf 114361826410556) (lf 10403029131)) (node (lf 12550824099) (lf 16643981412) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 113256409284686) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 87970459942926) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 954875280248963148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150619963546) (lf 837768490630152238) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909938767) (lf 1022408384273760268) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178765) (lf 103364025614356) (lf 3178765) (lf 3178765))) (node (node (lf 6375563279) (lf 1117019160485757030) (lf 6375563279) (lf 6375563279)) (node (lf 954875284611965060) (lf 837768492777685044) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 66528037642313) (lf 16845635616) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342663) (lf 8560289131788860375062) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597575) (lf 1105966) (lf 122056797306916) (lf 1597575)) (node (lf 33538393350157) (lf 13691027532) (lf 33538393350157) (lf 33538393350157)) (node (lf 8191291231262545068174) (lf 963872582355566650) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974899) (lf 7231916387398939181068) (lf 974899) (lf 974899))) (node (node (lf 774698310208405636) (lf 117656670355502) (lf 8560226107782356140102) (lf 774698310208405636)) (node (lf 103916265447589) (lf 94565516558380) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101255893) (lf 1135023662652145748) (lf 15101255893) (lf 15101255893)) (node (lf 16712130793) (lf 8560117990604973473806) (lf 16712130793) (lf 16712130793))) (node (node (lf 5838659603) (lf 1135020364721520718) (lf 5838659603) (lf 5838659603)) (node (lf 16980091061) (lf 918836583665713198) (lf 16980091061) (lf 16980091061)) (node (lf 139653010940110) (lf 936826794463068174) (lf 139653010940110) (lf 139653010940110)) (node (lf 3490079) (lf 7010456384819777716246) (lf 3490079) (lf 3490079))) (node (node (lf 1335331) (lf 11543543852) (lf 1335331) (lf 1335331)) (node (lf 5436416071) (lf 1144013269855060020) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 1022425978875985968) (lf 909411) (lf 909411)) (node (lf 3440987) (lf 6789194537325686030362) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1613957) (lf 13825531982) (lf 114360350015526) (lf 1613957)) (node (lf 8707709976289488486540) (lf 117661971955796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858317001) (lf 9371873843126332932172) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056403) (lf 5682263785514463297550) (lf 2056403) (lf 2056403))) (node (node (lf 5435957263) (lf 98964972716084) (lf 5435957263) (lf 5435957263)) (node (lf 65424633159703) (lf 837764094731173932) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008923978503880856) (lf 1144031961552732246) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 139104664527037) (lf 114358739402766) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10805780631) (lf 117656670568534) (lf 10805780631) (lf 10805780631)) (node (lf 17047216314) (lf 1008919572671741998) (lf 17047216314) (lf 17047216314)) (node (lf 843875) (lf 1044959918052671508) (lf 843875) (lf 843875)) (node (lf 3211569) (lf 6936714444521079078934) (lf 3211569) (lf 3211569))) (node (node (lf 810740302977712260) (lf 15435874350) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5302231115) (lf 927853678659469366) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 1022431477910601798) (lf 1859787) (lf 1859787)) (node (lf 3506535) (lf 114359544709146) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1253509) (lf 15436144742) (lf 108863462883376) (lf 1253509)) (node (lf 62125695688745) (lf 139652339056726) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107586579) (lf 1035940071327170636) (lf 6107586579) (lf 6107586579)) (node (lf 7852433461) (lf 82472901722126) (lf 7852433461) (lf 7852433461))) (node (node (lf 14027202705) (lf 138546787041285) (lf 14027202705) (lf 14027202705)) (node (lf 136901614280857) (lf 9298113870836938735660) (lf 136901614280857) (lf 136901614280857)) (node (lf 8389353557) (lf 138546787516506) (lf 8389353557) (lf 8389353557)) (node (lf 1148555360443678910) (lf 6493992585651732906004) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 102264984453258) (lf 123154228707424) (lf 102264984453258) (lf 102264984453258)) (node (lf 4765294659) (lf 123152819290158) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 1022408385213284378) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440955) (lf 8191201127926667378710) (lf 3440955) (lf 3440955))) (node (node (lf 3825541159) (lf 138550545711156) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323533) (lf 1117009263874179126) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 6936615359831718608908) (lf 7315497005) (lf 7315497005)) (node (lf 3359091) (lf 104464342564896) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286731) (lf 3539325) (lf 7010609514903689986084) (lf 286731)) (node (lf 3959791659) (lf 123157785346106) (lf 3959791659) (lf 3959791659)) (node (lf 131405666967751) (lf 918836585276473402) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722499121) (lf 7674566187574735667212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476787339) (lf 954857687928700972) (lf 108864402407486) (lf 11476787339)) (node (lf 33538930286629) (lf 136354877866086) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038389123694614) (lf 1008919573745631310) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130791) (lf 90169483231246) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840614172431630340) (lf 112159112331340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064504365) (lf 1116991671687872558) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087631) (lf 1022431474018287628) (lf 6376087631) (lf 6376087631)) (node (lf 3293453) (lf 107762072190996) (lf 3293453) (lf 3293453))) (node (node (lf 6375858199) (lf 138547391594608) (lf 6375858199) (lf 6375858199)) (node (lf 98531217821732469624815622) (lf 7600977391653600460852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 1022420480512458788) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490127) (lf 6493974574551758274586) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335443) (lf 12080701492) (lf 8560081975002093977638) (lf 1335443)) (node (lf 97318390292621) (lf 138552156323916) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092016033906830) (lf 1135009369000984634) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 679987) (lf 7231952416195958210572) (lf 679987) (lf 679987))) (node (node (lf 1171471) (lf 126452763508782) (lf 122059750096976) (lf 1171471)) (node (lf 103915996881045) (lf 810742496966901804) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101255881) (lf 1135023662652227668) (lf 15101255881) (lf 15101255881)) (node (lf 136905641238713) (lf 103363622961166) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 963853893275631750) (lf 116557292978260) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564735) (lf 102262098051118) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 15234875406) (lf 6510338129) (lf 6510338129)) (node (lf 3195173) (lf 8191048005539336503318) (lf 3195173) (lf 3195173))) (node (node (lf 12013838499) (lf 138550008840236) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 1035926877187637300) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 15235153968) (lf 811051) (lf 811051)) (node (lf 3342685) (lf 8191183115727181119514) (lf 3342685) (lf 3342685)))) (node (node (node (lf 319495) (lf 14228185172) (lf 7231952435987167510576) (lf 319495)) (node (lf 26941189349391) (lf 126458065109076) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085556937) (lf 9371900864724097204300) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 81373390077966) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 98962757812231) (lf 3288604689) (lf 3288604689)) (node (lf 93696104730988573316399126) (lf 9371783753541599313964) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117015867118911640) (lf 9371954913417183887446) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 139105000063164) (lf 5682272796012252938260) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 12416393365) (lf 123154362794074) (lf 12416393365) (lf 12416393365)) (node (lf 12819308721) (lf 1008922871206674478) (lf 12819308721) (lf 12819308721)) (node (lf 57731139018789) (lf 1022407285433204758) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 7305658333195195957270) (lf 3473717) (lf 3473717))) (node (node (lf 30239724216359) (lf 17046683694) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893214411) (lf 1035940071326974006) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 1022439175163199568) (lf 1663147) (lf 1663147)) (node (lf 3391851) (lf 90170691190816) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1384593) (lf 1106032) (lf 7010609525898806263864) (lf 1384593)) (node (lf 11216124826914795094032) (lf 917594) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 1035940071998275660) (lf 14430134467) (lf 14430134467)) (node (lf 16980549845) (lf 7010456380421731205134) (lf 16980549845) (lf 16980549845))) (node (node (lf 1812111379) (lf 918836587491065914) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 94565516918828) (lf 1531963) (lf 1531963)) (node (lf 8389402701) (lf 1144052852273938522) (lf 8389402701) (lf 8389402701)) (node (lf 3227907) (lf 8191093040436098662420) (lf 3227907) (lf 3227907))) (node (node (lf 4228128795) (lf 126452763508836) (lf 4228128795) (lf 4228128795)) (node (lf 13624729795) (lf 136347495727150) (lf 13624729795) (lf 13624729795)) (node (lf 9076843046387410583718) (lf 1044959918455324698) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244349) (lf 8560145016600784257046) (lf 3244349) (lf 3244349))) (node (node (lf 7046766629) (lf 13825065014) (lf 7046766629) (lf 7046766629)) (node (lf 1062963875027697804) (lf 1135024762163740726) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1957999) (lf 7674512144379207122956) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 8560289137286418513952) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 8191210142822503530532) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 136351925076026) (lf 11611234467) (lf 11611234467)) (node (lf 131405666967695) (lf 927843785336537146) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225344864161882050265136) (lf 7231862344203410636812) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7453250302387237781643) (lf 1135001673023848492) (lf 7674737355146901635140) (lf 7453250302387237781643)) (node (lf 93091568025198314593337380) (lf 16912449648) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16577716439) (lf 9298194954321929224270) (lf 16577716439) (lf 16577716439)) (node (lf 16577781975) (lf 8560036925811680657422) (lf 16577781975) (lf 16577781975))) (node (node (lf 954846693886673028) (lf 1135019265209892940) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1423171021246464044) (lf 113254932594734) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 8523604055) (lf 1022398488803180558) (lf 8523604055) (lf 8523604055)) (node (lf 3195157) (lf 114359142055956) (lf 3195157) (lf 3195157))) (node (node (lf 10551960982613441822734) (lf 11543167020) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 127008023044291) (lf 8265069185507607035956) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117020816129196200) (lf 15235055652) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3342673) (lf 7231844337501482516506) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1089541) (lf 12483338298) (lf 8191183122324250886182) (lf 1089541)) (node (lf 97318390243469) (lf 13825163342) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 9298194943326812946490) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007267) (lf 103363488743436) (lf 2007267) (lf 2007267))) (node (node (lf 79174434898054) (lf 136348368306222) (lf 79174434898054) (lf 79174434898054)) (node (lf 9002839869819446395028) (lf 927836086473244716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101239497) (lf 1135023662652325972) (lf 15101239497) (lf 15101239497)) (node (lf 1024123) (lf 104463134605326) (lf 1024123) (lf 1024123))) (node (node (lf 1253401) (lf 116557158842452) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 927853678659469358) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457250336) (lf 1022405086275698708) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440941) (lf 6789122477532624715798) (lf 3440941) (lf 3440941))) (node (node (lf 55528894341157) (lf 12482723886) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 9150620987438333214772) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 1022431476971077688) (lf 1941731) (lf 1941731)) (node (lf 3375461) (lf 8191201130125690634266) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1368199) (lf 1106010) (lf 7231970450385677025328) (lf 1368199)) (node (lf 34637770711055) (lf 139652204838996) (lf 34637770711055) (lf 34637770711055)) (node (lf 1008921229322190992) (lf 1008918473160212556) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121131109) (lf 6789077437138304417806) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805715087) (lf 102263507337270) (lf 10805715087) (lf 10805715087)) (node (lf 66524279136281) (lf 8486421102795223040044) (lf 66524279136281) (lf 66524279136281)) (node (lf 6107521051) (lf 123152819290202) (lf 6107521051) (lf 6107521051)) (node (lf 14093884496544902529086) (lf 8191029990041315360788) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1515673) (lf 8926396506) (lf 1515673) (lf 1515673)) (node (lf 12685090977) (lf 117653784674350) (lf 12685090977) (lf 12685090977)) (node (lf 107598678058756990325784612) (lf 999881587292880918) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3473719) (lf 8191147084731138834454) (lf 3473719) (lf 3473719))) (node (node (lf 92370185240710) (lf 113261777895476) (lf 92370185240710) (lf 92370185240710)) (node (lf 13893197963) (lf 113255738097718) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 15235530846) (lf 8389533805) (lf 8389533805)) (node (lf 3285391) (lf 8191147090228696973344) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1646761) (lf 16644104312) (lf 108863999754296) (lf 1646761)) (node (lf 97318323159184) (lf 15033204832) (lf 97318323159184) (lf 97318323159184)) (node (lf 5704818709) (lf 9372062994310682837068) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 6125039686479826386958) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 102263507681338) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 1008900882047959084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690034767) (lf 1144037459111051360) (lf 53332690034767) (lf 53332690034767)) (node (lf 3514795) (lf 6789194534027151147028) (lf 3514795) (lf 3514795))) (node (node (lf 6375612439) (lf 136348368306276) (lf 6375612439) (lf 6375612439)) (node (lf 55531042054213) (lf 1144050653250650158) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 1022408385615937568) (lf 66527500755045) (lf 66527500755045)) (node (lf 3547567) (lf 107762206408726) (lf 3547567) (lf 3547567))) (node (node (lf 11342766245) (lf 15033172022) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784583) (lf 136347495645238) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584210991) (lf 5903633720499123699724) (lf 7584210991) (lf 7584210991)) (node (lf 3408249) (lf 7674593222366639472676) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597573) (lf 11543085061) (lf 107763145932836) (lf 1597573)) (node (lf 12550758539) (lf 116561923440716) (lf 12550758539) (lf 12550758539)) (node (lf 122609439662223) (lf 8265096210403906191418) (lf 122609439662223) (lf 122609439662223)) (node (lf 958547) (lf 90169349013516) (lf 958547) (lf 958547))) (node (node (lf 9887797121270329483268) (lf 102263641554990) (lf 8560226106682844512324) (lf 9887797121270329483268)) (node (lf 101716973740181) (lf 139654889193596) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577650839) (lf 9298122900026426048596) (lf 16577650839) (lf 16577650839)) (node (lf 13872496543863466164280) (lf 8191147080333092323342) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237015) (lf 113258623877198) (lf 1237015) (lf 1237015)) (node (lf 103916399665325) (lf 126450682740782) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202833862863) (lf 1022407284896333838) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326229) (lf 6051225692985136201750) (lf 3326229) (lf 3326229))) (node (node (lf 1297089471455625232) (lf 116559775957036) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8486466154191170060422) (lf 954862084565925940) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 936839988602601510) (lf 893027) (lf 893027)) (node (lf 3473751) (lf 6493992588950267789338) (lf 3473751) (lf 3473751)))) (node (node (node (lf 565253) (lf 13690830855) (lf 103365233573926) (lf 565253)) (node (lf 130304812884133) (lf 13825343566) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192781) (lf 927853680135880780) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 114358605185036) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 139646903238702) (lf 1187857) (lf 1187857)) (node (lf 34638441930775) (lf 1144008871808253996) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711852185) (lf 1008923970718351446) (lf 16711852185) (lf 16711852185)) (node (lf 2072827) (lf 107761669537806) (lf 2072827) (lf 2072827))) (node (node (lf 2214797333) (lf 1144030862511161428) (lf 2214797333) (lf 2214797333)) (node (lf 69823216672815) (lf 112156897542190) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101206689) (lf 1022420479438716948) (lf 15101206689) (lf 15101206689)) (node (lf 3440943) (lf 8191075027137100775446) (lf 3440943) (lf 3440943))) (node (node (lf 99517413499043) (lf 14362001454) (lf 99517413499043) (lf 99517413499043)) (node (lf 1712329) (lf 954865381221548086) (lf 1712329) (lf 1712329)) (node (lf 1958115) (lf 16845865020) (lf 1958115) (lf 1958115)) (node (lf 3359079) (lf 8560145018799807512602) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1253511) (lf 819207) (lf 8191210149419573297200) (lf 1253511)) (node (lf 91277957943850287122137102) (lf 126458199326806) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839167571) (lf 1008918473428697164) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 7305586271203111387150) (lf 8389566549) (lf 8389566549))) (node (node (lf 11879456909) (lf 8926298166) (lf 11879456909) (lf 11879456909)) (node (lf 11511308765289616048152) (lf 8265069181109560524844) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510305365) (lf 136347495727194) (lf 6510305365) (lf 6510305365)) (node (lf 140204310388927) (lf 84672327663636) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 102264984453258) (lf 123154228609120) (lf 102264984453258) (lf 102264984453258)) (node (lf 104466222612640) (lf 126450683035694) (lf 104466222612640) (lf 104466222612640)) (node (lf 108203214782563847118798886) (lf 15234940950) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277113) (lf 8191183113528157863958) (lf 3277113) (lf 3277113))) (node (node (lf 126455045701766) (lf 123157382692916) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436448781) (lf 1144027563506122806) (lf 5436448781) (lf 5436448781)) (node (lf 7315693645) (lf 5682236762817187397644) (lf 7315693645) (lf 7315693645)) (node (lf 3457393) (lf 8191201133424225517600) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1812045835) (lf 16912539772) (lf 8191210156016643063868) (lf 1812045835)) (node (lf 3959873587) (lf 138553498501216) (lf 3959873587) (lf 3959873587)) (node (lf 14295802005) (lf 9298113889528636407886) (lf 14295802005) (lf 14295802005)) (node (lf 8121147447) (lf 7010483402019495477262) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1135009369605242938) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 1144008871808729132) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510338135) (lf 1022399588180606988) (lf 6510338135) (lf 6510338135)) (node (lf 3227913) (lf 8191183112428646236180) (lf 3227913) (lf 3227913))) (node (node (lf 1812127759) (lf 139647037456484) (lf 1812127759) (lf 1812127759)) (node (lf 117111747322053) (lf 1144013269854765108) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642341) (lf 1022431475360464928) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162439) (lf 108861718052886) (lf 3162439) (lf 3162439))) (node (node (lf 11879653541) (lf 16643981366) (lf 11879653541) (lf 11879653541)) (node (lf 52232104501263) (lf 1135030259721961526) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735119) (lf 8559964867118130970636) (lf 8523735119) (lf 8523735119)) (node (lf 3539321) (lf 6936768495413189017636) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p29793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c04885d0a3cf412c8f2c611208d478e766816d1f9947862bd904aa3bf172410f821d0ca211be2378471006947762e485c7012e45028edc5f90abd475e06d840b012202e2115c5e1036e08aa677c6bb0d7233ba8d2c3c7086610128cfceb704a6410a7cbc02d07ae467a79ec4c123493c568eb8a2e9e23018401281c69c973c5472583f91e213a067408f3d02fe3e5a8ecc021004605828ebca5509ca29ca8eac2e30561474e85a87b6a3a30ce419888eca39f22244428331111547362a385fd0d1247328e5c339239547360e8855ea39718043b1c6b70ec547262748854a38f44bc12d474b8a8a1edc3a58553052e15cc16886b4a38b19742ee86c58d6e1b123aac1290ff61d5416551c3a02a3c1c1499070a3830e2c6e450bf842642fa8dfc26304b544860db90048ec71b1489087628f1b1f843c651bd8a121b52249c4930ca146be0218045235d46ee1458650a3731af4109833105e51ef614b874f8f7a1f843a747378f761fec39b51b78e821da2870d0e10c6146d60f18da0a343016c8d0809ea367011c85251b1a11a153c80c51af85c60ada8d6c7e10f7924b6274892ca357139c48546ff8fe61bfc02d51a9871210a28c4c05b231206e28d3c7bb0ff6202a400c14900f11c864008720a34b130c03c47e990121fa4318471790061c5a8d1c74704e12b3e1888ac895672acc1888acea343465c37e4cab8e56067a631c4e318c5328665084f118ad318e27484e71895317662e91a118c6139465551a189be13846264c5d99b231742758ca6a22b052c0964709a22a1c228cfc39f085d46763fd8754a33719943f5c7fb0fd618c2389c8010e2546663e28768a2531a1c24491290ab9465e4018708a32b05540718078a3270cd419c8b24a323137c49e518f86260c44443518d81ca01e28c5c95f12c201e28c4c72f0df925fe2738a6a8e631fcc398497d92fa25fc03c518786aa1ad28c2c0db00f105960ab807882c705940148162a307083c18982f6a3030bdc8be84dca2ff0a2414383d0a2fb1db43bb87aca2df1b0434986050dcd4596345916ea26b4594373479d8ff61e723e6c5b30c2644d43e6478f8f6a1e3a8bdc0e700f145e63bb876ca2ef1d5c3e2c7e10f89449635e83352249204635e827f06660bca3b1c8110ec61b5e35c86d70c4e0bca8bad0dd10091b2e36186caa2e70c74366478990261e228b8c6810bf21b528b7c129059d45b61c5855ca2d702340b046cb8d960c0a86ac3cf07d11b3636186cd0d9e18ec86a47018e02016a8b4c72b0ebb1fcc3ae47618f621d828b3c463091545963218302a2c717cc36a47d38fa616ca8b0c1291f11201e34a86e48de71bcc40346db8d721b6a8afc07100ea06928aec1291ed91ece34286d88def1bdc3d9511b80b6446c16f44c981fa04d2262c4c500ea13228adc46b08da00d28acc6c3068a1baa8abc6c30d2a0d1437451558d860d1437651538c021ae4342833f0dad45461eb83d50069453e35c86810bf21b5a2b0c5470ac145362a4860707321a5c2b8514b879e44ca0ecc5490a9a076285dd0bb0da91bee37d87cd0b651eae37b87aaa29320243d243d187a60f4401a445788ae1e928a3c03102c1451619185eb0485450e3e18816a283152c2a68034a27f1a0c28986d4a27b206436a513b8bd21b3a89cc80710121f6a89bd0b50fb11cee2ed912b0c2a1cec89ac8130fb144ce2f69104a26317cc3b2c6b90dad1d1613286188deb448440843fd8a8e1d943b486f30dea1cf43e087d304c215841fe85b28df31be43a2512f8e7e1f0e3fd87c2a25b084c12d512b841a099412d51298f8a1f843cf51278dba447c12d512584fe0bca891c21304fe0bea36ac6b90da91e8e3d19121902620123a0c7e10e81447e3a087e1103104be05e80bb005201b409741d780ae075a88ec05b22371d7c380c7d70e0144661b4839c8ac7015c2b181d8857701140fb81ab038d0ac6158863b0575445e02b81f903ad4456401872881f703ec07c8650a2270a041815111808619ac336811ca21f124424b8650a1f715941db90faa21b06ac0e2510b80b20dbc1e7839aa21307e40fb8242a20f0ec41d983e8a20b1b0c10c85d0a207181c1e785d080030044000847706f543ee02b90faa203015c0fd8078a1ff03dc08a50fd81ee053c08a50fb83b600cc1cf50f98766103422c50f780b20edc03c50f59fe618447f650f381ee0aac08a50f1814e02a42f68242814f010405347cf86a20d6c83046298c5a18a431385b30abe1f3c40487c08e5f200c39750ef86a2410a876c05703f207723bfc8010efd43ae17d81970eca202439250e9866e02cc0ca50e785d20bac03c50e58d721a141a086dca1c70f0403c459f8b3e169431882f321c31fac3fd8766a1bf01b426350dd90261d8a86dc6b904fe1a1417d90c30dad115e379881488a3114403884568d9718ec36550d98d86086418d8306a1af1ae419c860104261b6c86182f6a17b151433285e1217943562de8302a1a71afc2f5866f06521b2a868c2810571433e17182b4a19b057417d50cb8cd2432635f86cc832704a40c950c78cc2179418a86c4a18b1ae436c86db0c36167436250c3902a43064048764a17f09f417946d18d7e1b4285ec1b70ab142ee2d9881510121f3a85cc369076219ac1c150b78d76057417b50b5902620422c9c66f0da116462c880770b25) (ReplayFast.packedGroup 6 0x1eca95dc5b105f54ae61a186d8a56f0d0c95b47e186221f8295bc6010db54ad618d9260a56719c436847f1868a0c7493887f10da1005e3b98016a563038c0d252af8ce20c9c36852ad866e084c3f752ab82ba0be2954c1b7052d15661bc8558a3bf0a048ef9112a54f0f2c3018408a54b07448b252a381660f1c13092a18df216ca937c6e90dd6190c937525188920f3c3039250a53f1a34374529d8d1e15c294dc5ff21c94a0e13f9282a53305140965143a286473294bc6970ad545de34481d1239a45dc16452958a8e1a243f5529385020c1286dc60321b5087e10f8306a52315cc2b5528f841a1bea946c7bb0d414a2e059860304b94a2613f9164a34b02cc30191a4a50f1f54245528582521a2c22f848aa50709ec5c551678252459a867c66d219d4a062e78246a4ff04a43459166a4fb0f2c0598603080949ee199827f05e949e60a58132a4ef0f3c291527583f60772939c06f00e606923f8c5b50b7a1fc2938c6330c761b9c937c5c5060549b6036845aa4d70a0415a526985fa058a11fc23f0ba1499e0a3812ca4cb01b42675263868a496a930c2190605497e1408650a4bb023c05e525b8432493a92cc21d24af087c8ad52558112029a929c1bf048549461cc8424a49f0c64889524d8d261814372448987121222925c02b051549262b983890ad1491e2b9869ca48b1bd4362524386d20e6a920c6c522ea0bd291fc0b31d511f563d087d4a47b181434983b5078615a291dc6050d2615c42b481fd0b3548e60b58f70a46f07f40eb523586f61df402d52338f8e1fca918c7f3245f1a74916c7990fe948ae3e287f2a4530b441595227811a02da912c3c32341488e37987f6a44303f490fc149025948761048594a437195c2bb869ea43308242cc47c78796118c3e087c722921e3c3d084dd081205fc2475217829e04523b6c33b0eda1e9290ac27d05e9484e0db874aa423023405e474981f60452137c6fd0e9209ba894c5df2251483e2248540a41b023405c520b88920f3c21252098d1a1b92903c0db017548163048806a40717a4364520181ca06928ffc495099947f618e90c8a3f743043f051f98c1247de28f86e4a3d33a1c0ba8e66a3b707fc0e551a18cd21ad28c1c2070b29460613a827300f145b607e812ca26b196434e42718dfa1d24138512b8cd21b22894c3790aa1449e10982faa247081c2cc50f38d1a43c630486e4a1d7036405d50db841a1f4a213c5c3084d43361b4839e8e9719943a543fd8c060ff285fc03923413e5e35e918090271ae489348098d7a43aa401c05323d11fee0108f968ff3151c894473b84ca1cea2d0c04121e1167e2d0859e8fe71a1c8b647f18d8244d23f7c6bd21991fb619a90da8fcf151c8ed47e18d7a42fa3efc6bd23051f5e2fb912a825f015409747bf8662448a3d9c6b90f650476020811c8f73053c87942f78d7a0bda2a8c5450aa1042e01d810a8abb151c2ae41bb807a06ea0dcc03d03710dee01f837a813700e404d409d8072027204fc039013d04ae026812a821f00ec08740b5809602d20e9c04f03a5044601d8110837b00f40de410d807604321c7c051071d0e36028838c872301441c846d98d721b622afc5470abd1ed640487b88e0b204c382479990261efa3cac8130f311cce3eb87328e1b1f5c38647858fae1e523c1c7d70f091bbe3f986ee8ef71fcc3bd47198fe61c623bbc7f30f051d663bb87588ea31ddc3a847398eee1ce23d0c7b50f411c9e3da87268fa71f843e947cb8fc21f7a3ddc7fb0ff11d363fd874c8f5f1fec3dd47758eea1eba3bec7750ef91e5e3ba87968f0f1dd43c347b18f621f2a3b9c7b10ee51d263d887488e6b1ec439a477990061de2318c7f10c611f563f786308fa31fb431847058fce18c22d9c7d50b651c0e3e885b280b71c1402d46fd8e06016a378c6fd00b5005e37880168ddf1bbc00b476d8eda1ddc40e86dc8f4b144419d815d05ea18bc35c82f70b62189c2d586dd102a20243d284dc85e71af417942fb8d7a0bea17ac6bd05e90be635e82f88dbb1ae436e44dd8d7613722a9c5450aa5155e2a285568aab15142aa45598a8a156288ac055222946be33691ae900f1b04403456383f2158a8fac1f703ad164e35f8592a233016488c514584324512264c055099144ee35f913aa27f17fc89f51138d86444a886c1f7221943f602190fca1f707f487d50ff808643fa0edc05703b5077e02b81de873f01641cf439d80b20e721cdc05907350e8602c83a08dd31b0437446e78d821b9a375c6c10dd51b9636086e48ddb1b0437641dd80ae07720e2c04503890c2e361830a8157010405540a9808202a21b9c54b06e5046e021811a822f010c08b41158086045205ec053017915c62a4857082630154098413580aa04d2099c055026502ee02980ba816f014c05b40b980a602e2056c041015904660218118825b015409651f3808604722b7c5490add15b62a4856c8ad715242b545698a9215a20e1c0450385072e02281ca838f01140e341c9808a07221c0c04707010e1602383848707011c1c14387808e0e1a181c6c306050c163618304860f1b0c18343098d860c22863c6b7218d1b3e35f86ce8d931afc36451d780a6475a677c6b719dd3c460228f1083b3015c0ec50b9808e42e28f8c2270446387a8f7c34502c547b68db8260a3d70f3c1f751e9816e)) (q (ReplayFast.packedGroup 6 0xd144e753d187324b0c2528571222a07f49e7c02f03ad4f3689f93cca7831fc44e653a3868a45ba918c5f50a8e15ec9185399829204ca915c5d7227e273c9d4924d0dd649bc4e38609061a151c2bd89bb0d8a48ac4065381a1e226ea8d4c345253d44fe4e0913f27024e8c4e18557139a175c2f993a90d864f3c36284e709d20c344de89b9079e11249e089bf0d06142423191bd102e1e749e889c70a92181c8998993218e26cc14091a90ca21a3c4e589c50aae27342eb93a9273248a28d4c825104e11b492b89b502c204a404691a9091d4f462f993a31386155c4e693c1137e46f440b87bb0d06139c9ec89bca79f17cc9d189c3100a42d48de89bf2783155c4e684e7094e26f28dec683237944fe4dd913f137a4e8c9e789c299571bfc655513fa746270c9d484b9094e272c4df93c1227e205c3dd93d0a7b34ea425c89cb0af61a729ebc57513894f469e8869ca7034e049d189c327ae26f44e08509094e26fa9ebd30713814f562bf869ca7a70a3c2a95381a746270c9c085f30daa4ea440b87bb136a4f3c4de866b0ce6272c4d989c505a615fc34f53cf8aae273427389c0a7474dec4e693a3139647f633491fca7474dec4e6855713861fc44e786790be64e8c36a88170f764f3c9e8c57f13894f3e33c93a90d394f363f889cea207152488153cb868a1b9a9e4c8170f761a729e3d179103a1d929ddd3890aa54c1e27384df13861d1e2ab89cc84db032c136809b232e1d1a955d3890d391b3634e922d0ab9155e9dd92ab0cd2272c33889b30cde26f44e2913b13720de42ab89b70d9a0cbc4e4857f0fe2273c4da82d3260d155e9558671136609f44e2866f137a4eec89d89b906f219a44e593c10a8a4ea436785eb132627240db857f278e1edc2ab53bba55627142a28669139619c44d9866f137a4ea49e08329063a4eec4c989b70bc206dc9e387b70aa615fc4e453c78d7a4ea4382846113814f163b285ab05e54f0e34f93b18f761f72955c9c92192480c4dc85d92762272c9d4830d0d9217ac4c989c50afe0c744db820f064e26cc13e81b70aa61edc86e92ab13811f460db87d1235a154a9e0c67b138e19f433c89bf139e4efe28e924ca77b1f4c3e853bb864e0c744d9827d136d4ee697e8764a76f147c92653b58a3e43ca9d9c3bb070d4ec625c9203137a26e427289c0a75f080c0e553ad84f61c129d4c653138a197433289cd275226ca9d5c3bd0701187e0ae81291e65122e30d861f0f3a122a9d4c32721914e9e2f985d9087e184a9d2c20f05e54e8e27c89c0a74317a4957539f841e264a9bcc5f30cf215fc9bc539d8cde43229bcd3790ec94e6e121824904ea02a292bc64f26de495c18453998afe12e44e55397889243520c9c341032548a640c8817235a1eec2a9869f036a48a29cac64305654e0e9c18818a7270a0486882b3029e045a9c8c7b50fb54c2e9858816a71f15fc2a993890d3d4e3623484cca71715fc2a84b0f8caa198458753898f6a1fda962d1ad25894e1e1258247037e086c01a53858aea15429c1c7cb0c294e0634289b4a6ff198418886c4a6fb44dc36a537b89c627028efc6c323bd2d362718b4ca6f344dc3095377a39a07443e48759059d04060809114a6eb114422d80db085d040607f81010d4f1ab43538650a5cb03ec9b4510b873e0e6c88592e4a6e704c49b8c10101fe194294ec08501aa02da1f9c595253a166a1f5c3f30b760faa9b7c287043a0c229b6c10b05b64dae3b0871ca6a30e941b3810d26a20dea9b4c14d022d4d9e068879308860fd498d5365829207ec1765363819200e402680ed26c31bc438b810ca6bf00bc0158166885b0edc2b28594884f109c216477d8c0a1bb2388c37b0efa1c429aec59926b701cc266535981ce116a9abc06d09994d560708458a6834d0422d53538b6a170c1f753518efa1c7a9a7c15509994d3630890b2a69701dc0378458a69303f488a534781fe0c229a2c3a90dfd4d0e2dd85cf04854ace2f592b2a6830f8c1f385d0a67f08241e186b30b354cf626684c70cd61a3c328533b88f211f432842ff8206021c17f8166a6731f143e853378206194299ac0ed02194cce0d781c6a6630a9408a532f88fe045a996c10b001a026a995c49d02614ca624284c6a64f03dc08b53258d660bb2991d2d502194c86077810ca63f021c054531d86d20e0a98dc08501aa02e236bd0b521ba1b5a98cc6230c5a4c5e3b29315a1860bca989c1ff038d4c4610081c4a61f13a4512530d8e02016c3918787025600541c6530b8f761a7a984c46308be329a983c6570cf21a7c3fe87f5235a42d42a8859d0ec94c1638287f4a607469c2a846278c4e0bca776c03b007e00f477653018bca197c36252ff84260972866c3b121994bf63dd8816a5f706a40dc52f9846e071297bc15123e54bd610c8306a5e70554263807103494bc618e92c904324bbe31d8308a5db0a2418452eb81ba02b2974c14702654b9e06b80baa5cb181c2e852e3810e0582970c0d501594b7e0bf8e7ea5bb19c419082810da24b6e2de8308a52b09ec94a52d986160a2409a52d78bbe156296ac70d0e354b4e2f583230da10b2e13d82caa5a3083494552cf8b8a0c2a966c6730ca14b2e0368116a59317ac963c3290da1204e3008812a58b06d42a952c38c0e1a5c1cc8568a5830f0c2cd52bf836e19942a952bd8682) (ReplayFast.packedGroup 6 0x138c52a546b8caa1fcaa34c0a30436025aa33c2130fd951962f680a707d51fe61c585750ff1518e2768a72a8c30cd44f8545394fe50c62738a4aa66b04e499a4011a8620fdc008410f8526514c0875337820a4cdaa2fc3df28bb01f4060809ca8b700fc1d58700a8b30ed403c545781ae50daa2ac3b308220e6aa29c71d0ec20b7a125c3c328a5090612085bd0495514e0aa9416a64b055c992545181ba02a2a27c3bb098d513606683dd013901fe03f809ca8971a54290920480231e4c3c88777232e00441d3838ca89316ec217544782ae4402a22c729033d510e1ed837a81ab021406a80a8a87b465c3bc943ca8831824375543f877e14fc266543d87c20dec008c011013950ee04385a0a87301449a254378036008c03c54358032008403c5111a222045aa19c0fb022d50c61d383f708854cb68cb932ca6d74dac088542f87c20272a16c36b070150ae3f487c10ac150a608a9111a22203eaa13c6910d1e0e7aa12c05106ce48d214ec29d038d508e2268f3ca843181c2b553218552485a045c13f26410226044808b0ba1507e24c84c8a83b00ec0cf87290e561c5c37f80090219506e1de8382a6c300ec9b0532f81ee4cbaa0cc0d5014d505e02080dd00f1102e20584170ba14ace1d28367071a1e061bd87790f01481630486ec9943109c1e78425280e4d4a631c6550d893176290920486570cac959436d86da0e12624cc6318ba328427684ef1891318e6318c5c9e2b3c54210941709e2288aa0bca490843139c2748a1e8833106421085d0a82b03bca09c47726a11cd61de859a8dfb1bf43b082da83a7013c1d4855b0dfa1cd40e95411883e0e6a86fc07121bd503e01580b68f07107c90640058f061c04002838ca81b0ec420f9242a1c7039c871540b8ce2071a963c5eb0c6e4b1a3dac5530f6a1f02a04c0c9013d36ce046914092d325a453b4d3f9a7e36346d982951a7946d60618d289733156c5cc5189852205040854bb38a922ebc5d9857b176136568c491b51b29501e04280b6a80b011402082489b1f15349894bb9828a03d408b4bb797722eda69fcd8f1a7e0a3c69c4d8f85220a4c6c7518983de07a46c441a983524622a00d4010de1343e06480d11a1d33ce6798a7ca8071bfc378870b265b1c5c99654018e2e04429ffc02100ba02a26d5c2ab19e936869d886149b3336646d581e51b4136660f981e91b314fa61da93e8a7fb1f4c3b482f8a7f74f846ed53798baa4de29f0c54927c14fc607b811aa7c34f849f893f98af615fc5414bb98aea2ee267ac54d265533ce2a48cf319e215fc67a4cf38aee15ec67953f7805202a26b2cd691aca0a4c69a53f580a201346a953f3819e09c29f8c54927df2a342bb8a84a7db15349f5c203038d1ec63d886fca7d315242a58495073d4f9e415882f00f14f96412882700f14f8e1dc8380a1f7010c87d53e18a924f7e5438a950aea2a3a9eec54914a2293c2ba8a4ca79b0ee407083e508b54d962a4806300c216524b4ca790aea29ea4b2c54912ca25842ba8968a65708040e350fb81ee021c8a048cf81ce11622b3c5f30cf21d922b2c04d1cce013c74c8d2f1a62014476193dd0ace15949b8932a8acb0144761804f1d324f742b28ecd0ace4f3487d8d311a5e18ec335936505763aa4747933b09023afc4678e4ea7bb0144761804f1d324f740ed802f2657052c99553dd80a23b0c03b8073093a0e7c0188130a79b0144761849d02964f7487d8673009e3a640288ec31a6234bc9e653dd80a20ed476153d9876a132a87dc0511d8612740288ec3009e3a6487d8ecd27b2052c1da8131099603d433690b90d62393c75f8ea905763a3c467c2930a9e233a9ecc04f1d3201447618d311a5e052c24e83b5279b04c401893710ace0e7a9e0d37102594e8e0fd81daa71703d40a28130a70319bc901537b83f2081c2b752d3838e0aec101856aa59b0a1c10e8302a46f15c491b8568966f10fc21d8b36a51b17b412450598cae4e2a809c68d279538d671a9013044a4162919c0df01ce0fb2918c0d7244d1b7e36f89c8a4574a3440b51f78d0a1d928acc69723bd455633492d2a27f152434b89c788d24b324d9d37b13991fce92286d48f47151c3f946df93821e8c27a86df0c8244fc4e791550f461b7c89f89cf0c1226ec28389bf08d24f7a3d1c9c70aae273436f86410c9e117489f89cf068a4ad437389930b8a1824185924f137605644d983cb09ba1e8c86349c7938644fc9e089ce8dbf27049e689cd27ae44fc4e786df2746271a36fd1f713964f644df867d138244fc4e785f10af648cc36f93810cfa4ea491846dfa27e273c4e093d9137e47dc4e5867d0be215ec91993cd139a456436f922aa467151c27a851f13760e2c91952958a3e1baa8fbd3cd139a270489f89cf0d1a4a541e589bb0c12138c8fb89c2a7af138c4e15295a27e273c34693cb27ba27049ec89bf08c61aec89f89cf275217142f785bf0c1218144dd89c70a0e151c343929504f21fa43e093d70fe54a5634686bb27521b0c32883090cda05644d984dd136a4a543d353dda27e273c34693cd139a27049ec89bf08c61aec9d486c3068a0c6418d86e722de26cc4c985bf138e4f7413c86510cd64f7e98389bca7bb1a1c2a38705100a431a9ecc9c1227e273c9ec851d13864f0627193c0a7b71a5437453d9a27e273c34a86e9227e))) (q (q (ReplayFast.packedGroup 6 0x139c537555183a21f5aaa7c5f10af619ec2af554d81de042aaa5c57b0cf61a7aaa0c32f0ef954460ae9510aa77073439d55338bea1852a96c5472a6546ee018803323751e863d0876aa9ef1964aa053898cb253da3a8c6592a590a6632c8751053211dc9c486a48ea319643a847ff8bea54ea3a8c7510ffe1a92aa4c37920b1551e0438166aa8b0e0c1f555438052045aaa0c67d0d3954fe03a80730b3554f62ea857f0c2554ee21a8612aa7317d42bf85d506f210d4a9bd05927234e4430955358b5a1faaa70c56b29c215c2a99c6870fd536862ea857f1b425302a98c7410f96096c30a81cd252154be3d78702aa5b151c33d94e4aa571814349856aaa531824a845527a36e4a2aa92c6bd0f4e1eb43f591790b5e0bea9b3c6ff26cd1f1e1c587c70f45481628f92049d0b3fbc742818d1e8154261e79508aa4701140208240a7134e2482c552182ba29caa8fc1cd0ad55476016951c889f113c1c151eb889247aaa8ec03102d1546e7eb8f8f03063cd2a8cd28b2a22452439e55178bce1f4a73ece7d1e7206347ef4eab9d563d9c0bd8e589d5705dc0b98eaaaa2b0864140831f0611544e54d857b15215446230850f07961372a87c17b1ca954360e894e6aa1715ec30a5509889210aa9c7c5d5271d541e04480a8a7374e6c0438248aa0b1c143db550381be02b2a80c5b50b860fa21b5c36b070953fe1dd8382a9fb0dd41f454fb8bee1852a7cc68f0ad5451e01691468f2f016c3cb8442a9ef19f4350439780b20e5c01a54f580ee132aa79c0e128dd53c621883eaa9df1e643ec54eda66e0582a75d115094953a614394bf0615539e33d85f10af6157c916869e80230f7c00845618bf60e2c3e38560a9cb1aec23087e8a6231f142b052dd8ce24b2496e94bf2621538e04380aaa7271bec3ec52c58afe195c2ea93830ace098c40c92c504854c46140939301ee434498882b4a7270a049c981c500e6080408b82b4a9c30edc2cd54df842609fc0e882c904b653763a08756a9b740641148e3aa72b18cc9ca5253842e494aa6cd1ad0f96154c1118614a9af3aa49cc8e66a9ab484405e808f0611534e0b68eae828b4e640998145056953462ee865d0aa5533e01a8059294d53362ea857f235a1f2c82c83db0c252046362917510214a861e592a12515532e10c8242a99352fc9b751c783a2471ca5953fd8d7a4ff2a63c2090b354e0e2f985d50ace15fc9c154c58d1a1b9a7cbc57723991896288815d0db61b642d585a90c4a3e5a37ac6c50dea4af2a61d0c70dea4adaa60c6650afe52920cac6010a3202cc0ca86dca62717b49469313048d52fe015802f02c152f62fb8601197152ee36790c90b6a18cc37353c3a7861852a5cc5e10cca15fca529389257d1b2e2f582190d954bf62bf92fc8f6b17542ba87b529654bf619f94a525fa159a39cc315041a0994863822b0e72203a922d2450ec952de2eb86610cf2159c2bf8819102e20548d687bb0de6154c34f828f0d8952d69bf91750fc152ce2ba91cca74b09f418793a4a94b0b4c33f869ea547180c951542b8a8e50aaa0ec13f28394d060709340885b07f4216533d8a924cf2001c04d000551ae2eb94a4802303340085425874a50920e9c1e903a54db60a0936c8f8f143c3e353c78d0a4f1aa1ec06d264d4dde33c946aa6c70324a1e529982764d8a07ac0f525314d761e1935ca6331a249bb45a78b4e4c623b6c5110ed91cee2fb873aa95309fca5454a78c0a529a8fbc5f323ed52560a09494a31b01548c654b1827e0432a57c50525794c3e271930ea43719ec90d51a58a064692a56c415240d51fe1e0912286430c84a3f543f82aa50faa34c3d328d10a76100829ca65f0544997473584061cd2992c20926494bee0f192faa0b3175482c47a38bf61e8a97cc1ff25f14a6e28c929a8fcf1a043f347bf8d7a1efa08ec14d02391ee602187b8936f1b7c4db5419810a5062a55c14d264d15960258564a63b0ec498e477d8d261df22c9c5e90b25490e1d89242a2330ec488c510d808a44329e3c335278e4492a54c20f066a0bcaa53c693246d522e142948aa94b49148fb511fa23e4a2a93ec50f24f916762ce85a5262d528e1e184ce82cb08140b254a183fe070aa4fc2070b350ab63f487530591053e0a791f3055a50ca986c0e101591c8e1df84ca800b0ef42cb4003a61a001400187230255483606d8415241952762dd842a86f7045c8f98029286e0704053400b80160deaa4dc0df28dd526606c9226a92f17142e7842ea92b0a4c08847098e12067a229c3d908a5524e91d8590a92316d42e28242a1c7009c1c04095840e438a049c09501261742a47c0e7040e09daa46c0e508b5522e1418034a91300cc0e251f5835647d2a43c0db08a546360a3918ca4bf1b0c92f515185060a148a8548581b2200aa41c669240532361d9839c99073234641850f198d323628a850b19194d5e038935684bb17dc12e4bff97ba147c5ff5481a19219a433889e4a8ff444c33885bd0da151f61408319219d5196a3283e8a8ef51dca29547b868a49c20c9c517032551e61898a0ea173450485c83690ca20a1c01a5453a8a629a2a3bd45328c651daa3ac54b07050656a3a8194a70b17549c25477a8a629220c9d2bd032651d6393881aa8e7514c653546d887651b2a38c0dd28df021c053546d81663b1aa29d45309be) (ReplayFast.packedGroup 6 0xbeaadac27f066605ac17d526580e249929d8c7cb2c011b2e2bf93d52762580223ac6cb0cfe09fc35e8a6f08ea29aa365d5b509be1b2aadac4e70532147434a86590cfe0bbc62e86e902c60cbcb0195b51485580e13f867f08c2196435e8557042605743f78d7121c10a6626d829914e958062fa843b0c250a66273829896230cc4588429989b609fc2728a9f153228c42f4913b255e0c3454589e90afe0b4c14c55ff8afe2a2aad5c1d12b563e5aafec6050ad655ac0e6838904c2101c916c78f0e8511d632c8475260944d633f857b2b5248b489a51b984fe46e2982c545260a4f52afdc4db14e957e610982f2ab6b1184ada553d8bea10eca9e55dd8d2e5772afbc36907014aee8609149257557d62f98612abe7138451755f189c629baaf7c4e313b927162b387a5ab8a205a26dc7a502ba136c19a867f0ace205ca3395c5138957b610787ee8f4b0cd426d8567102e19fcae28a6a89b7136c3d255ad875232aa26dc6550cfe136c4e454a5890612dc1c044db94de2a142a285dd04fe1af4ad694671032136c40b52bba57613723d2c7a5152d136e3f584db294957163dd93d4ab7f170c1f854a58d7a180410987d28f57196ca5247a58f564e743d587a52b7e571419a8567102e1eec4ec94c1149956fe3d5913b066a56fc53595eb89ca289a3d2c7ab066a19fc13f86cf219217ac32986710f4a18c4af58fb909aa29baaf5c2ef02c54f5632b93d4abd310ec21f8c3eabcf13ac5154b8f887e2e3aaf2c657254557861dd8482abbf04a466253c586ea120a3d2c9ab061e278a312c6250f491eae18695e12bbe4f143d595e502ba4f14aef830d2bc21eacaf2827f066a0bd4312d179103a1892af2cba5064a2bca3d5c30d2bc24f1419a94a922f220743128a728b5345e440e876b0f56118c28486dd0b521372af0c67f0caa1672aefc65b2bc14f161868329064e4f1432d95e4a78b0c9c194830d066a09fc33f93c50f76577caf2c995041e4f1c2f989e2abc710fc9bc55e1861a19fc19a827f278a1eecaefc2d30d4157761cc84a4abb3083caec55c18bfe143436e55798bfe144c36e459d84fe0cd42ce86c52af25702aedc1572ba957662f993c6abaf01bc03682ecabab1c8c2a055d3845a08e42e855d1a22e0d9299cc54726724732a33c60128cd2eae1a08baaa4a3146c92855cf89ce2832968c26525a1573605985191d65572e36589f6ab9302cc95342cb85a60b2aae0c59d248955e640285ab21ba4492365c6cb2b8255e41a28a808e7715ec0e8873aaaf3196433f9578ab8f0c9cae2c671219155e65078a6914ee270c35e827f2af24ab2ae0c6cb065e570291fc2d3247d04660118118ab8703fc09a55b5ab4a54422d6c50b0b59567e32c8379255554de2f586ce975756d428b879d1755547e2bf9536a8a71814349951ea54715fca6c46cb8d9627da5b2c5b526a60fc41dc84588233017c08c4b0b867a151c95146cbab3e1b2c3f894528d971b2c5404aa580da09da365d59f28a60c7436595c314f657145858aa529722d92ae2c67f2b5a565453b55c3ab3e0c84a29556f862a55baad6c33f2aed567e4fb869b08e613145348461141e09fcad6865915021a54acf55adab5a27daae0ca7b14ee56feaca85668fa317843e855bd841e4f1aaddc1d10ece467416455b988c2117c65f55b786f24232ad6ca0f0cf21964ad68a68ab6b145c9425249878e184c9248400aad3151cab4554b901a202c3e287bb2a954c46988879eaa97552c15e954eaad315ecab455b38af656c63df9199239956be18a9244a5470744951447588ea4aaa980c20f06264c048ba82f2a55715fc95590589857139c61555178d7a083c1e39516ab5b14442d655aba25e0982ad4c1d12a9d16b6199827f0d7a11840ae95a509ba16c42d690e10fdd569e1699074ab4b0ccc13f815d2a4915762bd855cab4719e48b1445788ae46f2ad0c5f32379567e374916f138613d453c83370cf654d2ab4c65908be55a239bc5490b22376a115c5d504ca4afc39b822aa8a3021ca28429b836e4afc3a7829aab3b0d0c3b2559b86764e92accc27d0cf24c5e19c860104264c5aacbc265270556562bf86790cb24f22ac9d0dd0f6d54d60ae86bd255a54943b3953509b9564630183c70df5555e1e59556ab1f1b9c37486090a4556362e28246ab1718049bb55898aee1f9a923d24725854a3e1e4928ea3970c4c10785e5239533c62bf8cf0a6030c4c98055878baa1f4a576c31315d92e5e19b94b497232e5c5c84bab902e1eca5cbcbab086a2e5aac2c6950ca1560e512837914ed56061dc8424aaff011402182b8aafb0e6434b8607246d55ee32186ecaa0b159c8e995488bbf145c65f45598bbe54142ac557988c2151487046318d7218c2ab2c6bd21825592abbc6010ec955d62f985d724894f163b393c48c63169c31887eb22f24f1640b93c48b4f16bc2d3517da2fa1372649cc930a3214446424c9399b6143c649545388e6514aab9d0891d5e55c60c68f68aadf02cc7575565aaca1fa21cbc397246d55b6a9f94a2a75b19fc9d6556b8c0a15a2ab4c67d260a53daa15c38b2855559e0378596889f0fbc22783f0aacb16bc31682f2aac7057453a556180ea1152aafc3af0dfd3df62ba8f7caabb139c53a555b8d1e15a2aacc04f0096097aaabc6030fa5555602b80590ae1542e2f8950aaaa7)) (q (ReplayFast.packedGroup 6 0x56ac65a924d09ea14746538c9f261254d221bc503066e05741e58725086e1da43d486f68f5f18bc26e4437833602cc30183cb066e084c35e85450e821e34a9285372516098493e85d503ca10dc9f9472582ba0f2c87487252292430437bc4dd0c5e449a366c67d071617ec36646d9816604a4a6b46a5a45e18d6339863516be295a29bc5450db106762ea960108761f743f187af0f761bdc2a885530d4a14dc1bb81ed0336067437e4b5f8ce218d45af8a9e97af1d048964b5f8c6a55725a2d22318c518e631c86330a424f424e2c679138918d631a85110c6a13d4b15867912fe194c31c8633168a2c6c28b8519195e2fac5eb881727a21eec5fa85770d392d164bf863509ea58ac33c86530c7218cc28b8519068231ec5ab8b4527a22d7c2bb93c9229d31eeb158c7b0c6a146428b897f0cf2454c40c88170f8a1eec7cb959514da32249238cc29953136c4fa4c9b89ce2962366c5770d9931eeb1586350cf225fc33990db193644a45f09153195231ea894c5110c6932a640c88170f8a1eec7cb92471951436e33989bc995f1804ace4c7b8a22146463d4ca98a22328a64dc5110a2e326a63ec4e713e93136857853f1fe1301e8d691288db3178486d463592fe58ac31a96150db22efe3388a968db358ac33c8635177e25fc36c95952aa52efe31a84e716a30d0c1a08b1a95cf050c0cf916905b51bd626d8a008ddf139c4d14635ac5618d426d867313e118d6573962b0dde25fc31a8673158a1bd41868c210bba568c2f9857f103246b43e5905929a2184c30a837507b606d42188263180e4d0c59cc5ed07d11bd64bf85dd0ce6194c37a4ae78c6a19cc5738a088deb1bd45df4ae7ac561bbc4bf86790ce60c4c8e28805216a518436c46ef8ce219ccb1586351846136c5f446358ce619c431a897f2c561bbc10c831f24b60cbc65b95a30be64b1440c85ed299a3132377c6352c5625fc33686710ce62b9c2f08cb7195e568c2f988190f9618541328b528c6b58ac4bf86790ce60c6463e925b04320cbc36c88190c6a2d442f992c5299a17b459c463592fe58ac33c8c7d24b60cbc36c88150de647148a488190f8a54540ac821904420c642ee82ef0d721514339828d195218d4524831710922134519876f0dde555a31ad62b12fe17b496286730c6a2f940e89588995319c43398f148c6b58ac4bf86730c6a17b4962910319651bbe2d88211042a137423284670ddd31f6339899f0ce219cc78a8673149258ac4bf85dd2c6a19e43398ca90daa4ddc63e8818995317cc3008b5098fb1f14b15897f0bba19e435c85450ce6194c36a92a3102e32a45a8879d041a2f94aab8f9718fa32cc9289167193951ce338867328e558de33c87a52b4558d629686710ce651dab19c68314c50bde19b82f68b3b0c4c2ce563186721b6a98fc163263e0864123562f9396454c4ff46278db61b642d58626aa4b084caab5311aa4a13722d6c68b0b594ade40c92b68e671ccc3af5125a622123a870c6b904fe4384892562bac5619b4538562d8b2242cab15c66d0ce6294c273866d0ce22a6ab14c5f30db5589e132825cac4b117c943c6bd04fe04a43459286901304a440456238d0e1f1a84fc575213d5886073845498ef139463b561f872a48dab0ec6850b3925fe4bf86731499491e3299246876f0edc101859aac3713b4ae553d18c0e4f42a70d1f503825382376c345249e1714376530b86320c12917c345063249c24bfc97f26151f9e33d922f0fcd58662ff850d0da94c2e3388a88997719e498595a2995f32dc65d857f195d585e50687b1853227d22c5c7b10b155856aca95a2ac27182421256118be6145c34186d4ac1f1094b06c3b5073d581696a9334ab773b2c0b98f88aaf31a0c8b1549b86f24292204c78d081106a60f181a8847708eca4d556b826604b43489370aad30eec023805301b20592a96c14d21fd53de144830a9c4315dc0e88e20a9eb03b49b0462586761892a74c21d29d14e7e3419578a5af198c96b51298cc644a295fc5e1257d48761e1921c853b06bc14e52298cae48a285cc05921714e26037859a8f7b178495f81b70f794c1e09f9360a33346e48cc95a89b7309fcadd91b8961304a452c476ba34a1e3c3b547ad8dd21bac31985b50da11e9e109939e8b5f1a4cab542f98f4e1eb43f591790b5e0be2244c3bb099511d6109952723710a66b0382990d7a09fc33f8475161212241698baf93aa13944ee448988be1964239869b09112c2614c8475161229942788a20961311d4b0389db2c0a0c3418786cf0bd6268214cd60708ea1964239867f0d3609fc35e960d08be0a641698489a7121fdc3f48db902ae53d41764299aad2581c4f3960d08be0a64b0386590cfe09fc35e913b061a2c2419891b92aca1d9c3cd87f72a5a1faca7b85450ae612245d74b09a60e2c22b06d56908ea299489d830d2c0b11d432c867f14ba1514b02827f0d7a1fac3b391b9137d2c0e1878b02ac0f581c239960bab8e3c52b03d60b2ad3139c23a84db2aba2964b03847514b209fc35e924d14da55a4537560b88ea4e84532960b2c0f13d4b03560b88ea4e84532960b249a09fc35e8a912ad22a5ab05c4db27422a7ab03c45f08ea196433f827f0d7a04a4b03560982523dc2b03d2850f361fa493c8d5cac0b117c230847514b11226349924d2ad613d424456038666) (ReplayFast.packedGroup 6 0x148aacec4e9146d37062e38159071216fc05784310852172432681851b820c341848a0702ba28da6e0cdbd1b823612acac5b70c6e1b2452155939bb648bc6e95589869a1b9aac3c53d2401558e6e9930b8a960ee498555579b9e0fe46e4555580aa03f400955438a7254de072952582aa0692a8cc54b07760e042e385b70a7605541f7951181ba0692a75c14d03494c3e1fd83ff1b8d1cbe0a883bf099919c60a6920086ef14d451242dbaa86029a0ddd30f2be629fa079ca7309de288a078c0d70349004e2a6854b008219c2004c72b0eba1ca43978717028200ec0f68293292a042c16f82db0012004c07980f10cfe196437f81b903761c142f087b706ed53760f994388f53082435987a8a9af02dc014812c846b193431b8235056a363aa68c5770aea2a52a58c1731a35347668e949d82d605b468c4cb58a0232d289cc61522721c926e0c34d1b81520631f85490c6e461435a54738a9215340fc81da9a3b35340bf8d1c987716dc31b86c8977727a4581ca9f0622286a559cab318762c0c5dd5463aac6286aa2cc6890bfa0cc4a6f4d8983a236226a2cd811a8a344494c8d58a89335f46bb855b1b05368e6d18ddaa74715242a693a29b47368c2ad8dcc971b376c6e2854f1b2d2c465888b8ca7e715242c853f19362286c1898a9ea7a34afcac993a4a76350d4053539f8a9a488a559cab3062a0c4c5c640058a92082400242a7838a0a9c1234b45968a1a7a9cbcd4b1a3605cc6b15343874e4d8298ac1ed03e2362a985c3e50701366e2a4854b093a0e7a6c4cd890a9e366a976c47f248d0fce1e183f2a547365c6d782251a294a266e985351b0907660fe81d8a4a31524399c07100de165216ec2dd0e664bea923c3bb28e948be3088dae846b153411a922383fe07128efc00d296146161e191829b6703f46d95175878616528b8d26522d30efc22c422b841a08aa3d4c3c10f51459e0ce957f23bd456628e86e8a29f0efc8c25135ab9629f2894c5b5293924c6ae58930a2130c549f350e98b6a512286dcec71f2f0ffc8544e59a15e42ac1fc8eca996b17748b8857527622062653c6050d265552651d1e31fe531ee1da83bf0849318e0fd81d6924b24944918034986f190ca754c2988920faa612c5ed272d0f361e684dc832b0d0c0ca4c2380b2516260ec34106862c8a60dc281261530068b294dd04c1202613f88088b570c9c9ce425f863a4e7212cc25f0b56096237bc5fd0ded2ffe189820f06722fd6300861a97df081413b4beb8bd60c8c3674bc3816639625dfc3332511087e05b9227043d16a60b68eb285f7142423185a925760bec40a85ab0db92d5e34185170db918c622f86830c612c96186830f29012b8e34086dc959b1a246dc497fa74a430c9cf48eb8a8a561a3d8c213251646dc85b42f784260bda3d4c5490b2d1d8e23195348c4345a40cf461b8ec6186c31093148c371d9430d87628f2b0cd48fb47258bae1b1237bc331237207448db825a8ddb082417646cd833a47d40eb81fb05651a9610181c4843b0a1c10e830a8ce73da40b98eae8237046c9f892ec8ce3021c01a466d865254da31cc19d008a010c15b4635833a0a04abf9158829f0674159814f05710ede2b883b70ad50676339863909ce58ac339819d0c7219f4329866d0d3a1fd43ca850b22ce1fdc8a486350ce218cc3528bc32a22137c5ee8bff21e119b64bf962b0afe2efa31cc6392c5619ccae5867128c518e631c86350c6647e451b463992fe194cb15819d0d9a29b4b1586730c6a45bc1a28a0d2c0e27d221bc21302ba54620ced62b0ce619b4b0d962b0ce619b4ae586f712fe19c40ce82990c722f7414c88e711d610dc5fc46398e4a317431a419dac5619cc33695cb0e4a18d44bf8671051a194c3198639178623ac47386ed180214840ce46398c7258ac339866d2b9619c4365c4df19cd18e6b15867f0ce619b4ae587250dee18d44bf86710c6617542bf85f7226a1b2c9ea87fd0f96185413286390dda0d14290925b15c518e639286350ce2306431c8c368cdb1c9437b86730c6a58ac4bf866d0ce218cc28e86ed0dca493437485b50b8a164419787b10f522c942bf829914261cec0e88acd20960c9488481dc8f6319cc27386732c561ec433987250c6a18cc28e86ed2b9d1c96352962b0ce62d5c338962b0ce61a943924be99d523d8c0b98fdc96af2d5c14c84e717d52d5e2738c24964b175462e854517862f742a88bf88e4b1c945f747a998020a6461c46f78dee1ea20cec19d17b91ea633986352c5619c45928299245e2cca392c29918511bde37b962b0ce6586c33986352c5618cc5ab8b1b0a3a0a643768b2a8def139c33941a9809e06a22a8c6bd0f510dde1bb85850aa10676281857f033919ce33986f70e4a292c2718a4897c346b4a6847258ce626f439286330c6a47e43398a328fbf0c4c3ef8b5fa2ea4712392c6030c6a1a94b15897f0ce618cc392832f066e1ba48b78c210a3a284c2bf8c1b183a19ec3e347258d4a19cc3928a088f5f4934b1647258166180c31a897f0dee177435b962b0a8a19cc10987af249a1c943d4c50f0f511ebe4bf86f70bba1adc2a2867309ea29243d4c15d079654943b487a90f5e4ab2392cca32b562f8237bc6710ce62fa433886730d4a308c13f8b53066258ac33f821328e618d44bf86530c6647e463f86030166)))) (q (q (q (ReplayFast.packedGroup 6 0xdfc1ec8013281208849cf94731b29078e6e283bb0b6e4bb42bc85c7023e0fbc1bf924708e6004c0cc80470a9214c442f8053170651ccab482351b2a078c9068db31baa37241d48d4483c737141dd85b725da15e42e3811f07de0dfc42f94732ad208d46ca85491706353438f8013027e37141dd811f06fe491c2398ddb1a2a35cc6e680c903c5217e009871f023e37142bc83d9248e11cc68193e91732217c67d8d1b1183032404592d500fd217e6e285b70af2171c08f83ef07760dfc009885f0e3e04fc07383d9248e11cc02380c3118201540a591dd00f203ac0f0810d26c21c6c386945d1a260ea46864d03802614c46eb4b998e3e37141dd85b70af2171c08f83ef06fe039c92384730026011c9f4941f118233ec6968d251a320ea494c81f503d2348ca238d2091831c7c6e283bb0af2047c1bf83d9248e11cc00980c3118251743858719266a357a460d3f51a26343467f83a9072207a4a398d068e3f37149768d48823f047c6c1801283c70ea4436411f918208ec6e2930b25da15e41ec924708e6004c023864b0c9a047c0688d371a8635b402980850116450438f81070eea052c27984d31732373a08fc8c1047637149768013023e34d40f1816d1a2d078e2a692f91b8a4bb408f8d392616350c460823b1a0615e41ec83bb0026011c325864d00a60214a399569228234ec69e8107009e078c0a18d9b1a820e9c9b3411f918208ec06f8dc526160eec97680470b7e171c325864d023e014c0429141020e052c6cd80b9084a2e6624c8132823f230411d80df0a9a4be46e2930b0776004c0238d3f02ca047c68f816d1a96153497c8dc525da037c02383bb02ca230411d8d65261635b43268637056e16fc2e385490296366c03c8429040e07e46b38d6b1ade0fe45cc4d1f802604fc6e2924708e60eec6918d1b1a52347c68c81ed1b36349402883a710d9047e009811f1a9d34fe00980551a7e353ea4e94b09a7f004c68c816d1a95230606f854d25f2371498583bb25da004c02385bf0b8e193431b82b91afa34fcab481651a6e015402c84291b3a369c6e08d531a32353c6a883f9052a23026e0c013027e371492384731afe4cd26d3cda70025367602a80131b3a369e69481731aa9367629a80129a7f004c69f8d838a6a360a6c5c3a70e01360eab18dc49b030ea43804d3f9b8a004c06f930b1a7e501c69b4d3f9b8a491c2398d7d002604fc2a692f925da34fc0888d7f8e2e51126becdc525da153497c8d0301be4c2c1dd8013008e350c29a80d11afa01540a58d9b02ca01e46a08d3d03c201441d38143195535f60098dc525da4c2c6a180d10a6a153497c8d391a6635f469f8d3d28e607b469d82c115cd35f60098dc525da55a46bdc1731a2d0a9e2e485b70a9a362c1538cf49af34e8c6a6486d81de4d82432c5b70a9247ac4b4485f8a92012c42f88651a5a15d44364d779522293c2738a6c8537199414d4d69819e03246844d6382d634026a6c051009e367269bc0d12369340e01d803d1a71326e6ad83a91aa5082e0ef820a976727cc26d8a0a8e2715245d9871329a215fc5da40b599362992009c013016a3612157c2af27d92ede9178dda816b37140ec80b49707104488c40b58af2491c2df85c70b6e15241f78aab0a76129c866842501692aae06e95248e2715245db8bb2816b4c6c69740139b8a004c38980b48eef1754a8f47139b8a0764389426d83ca089c129826c8e2715241fa9119261e5464aab470793a2136c4e943bd907221dc26d8832870b14f433840b58a920fd488c854b1afa0fe41ff8d7f1b020ee498594750702340c1ec945d0e161c6497684731a6e4cd429c95f31a99004e6e28013070a35f41de8549223202bc2df85c701690ef66be83b10a9244642068d81031a366c6a6438583b202bc6e285bf0b8e15242a58385077a506c3839119219a10ac28d92730956165a383c5c70b7e02bc2148dc5070a1c1c6e283bd0a921652383c20703fa369c6ce825313750e1605785bf0b8e1c1c2148dcb0a9228f41c28a3a8e0f16fc2e38549223202d69f4842a8027371400980b503b2374a1c8c13929e90dfe2a4918283b3039429f9524816b15242a58d7f07724c2ca3a83811a060f6401c807d0182027438587070e2602d41bf81d91aee094c8c18d7886ff1c643bb84730096360c1d492ed1a6e4cd46a6837f1af605040fa86fe86ff4e8c6c183a9071251241c884852731004e1c483a71b8a37041bf801290872e0c5cd8313155515e62a5960686ff171c1c485bf015e10c42148dc50b6e15242a58a3b147a0dfc1f78381143a0ef41ef8d13070b15d451f437f9b8a171c1c485bf015e10c421483a7018e012c06e8579146e358c421837f0709210e271959486ff0554423837f282e07841ec88430a9228f451d8a3908861e4c37f92ed1a6a050425c8d69148200142bb8d6e9ac7287405684e9258e290a1c2ca370a9228f451d854b070a506c5198d6f09ce15dc5219483148115e62e383890b7e02bc21494712aaa4b1c5218a3b0cba37142a48a3d0c7e192c9239519094a28dc51a84e30d0e28e425c8a41255628fa009c5c70b7e02bc2188429018e012c2a48d632c3655546a68a3b147a211c87d80131a6e03ac09c83bb248e11cc9b081e10af216546c1561b8862171c2db854b07de581e1dd8380ac03138c51b55f38932) (ReplayFast.packedGroup 6 0x33fe0338043008e01ac9c68482925324a41f84cfd864e475267dc54523351f5623187d524fd33e60c3817f1e7d32ee74181831ca5326e0218047033a18e4646c64f09052ede0218047175318cc320848297333e5496f8f3a970716b4094848a92970fc41f58929879e116248ec837053220c246ac229110d234e2ee85e51121232e47488d305a62642463d1830d69219648485091215217e46a88cb09f2231a289c9410a26247a283c85f0a12141c494485f9296143448e47c7886a427a1c6c36700b650943c3847326520e321d8c3b12bed1ea61128f488e5718441d7826e8e3f43c492683a08e27031ca2d4709a5ee0674a1946f188f612043284675a26a292a2bcc6f51535150e2758a0487ff283c156c4e3141908d65068235141e0ab433784e314310ab611a8a0f09be2822153c689267108d60ce89d3054e28643348a17046a2842153ca110c660a9c50d89b723f2281c0ce89d30ca6573c504866b141a285428783cb142e17742a286b70c0615fc3d7851d141619f423187c7142645bc4f5832f04f60b4c6d082ad049a4ef2153c2a7142e19a450c866b0783573c504437f8afe17cc2ee867906fe458a153c2a7141219bc50c8a11033a274c50a94b7068227aa1bfc81926ee32ec8d693d2854f2844239869b033a274c33a8235942a15fc3368999257e46b43fe87ab13d5047e08f909d07f2426208fc3ff07f6425a024c32523e5004e2e385b707e1001e06480c30092343c67d800719fe358c90681771a21001e0648049000e343c0098d13018633eca398d07023e34342ad82a700a636cc11a42a7800a1524022896f0a9e341211ac0c90092030c67d8d0f1a0252b40b88d108093030c0248d2e823f104408f41e38d0a09fc17d411f8a92152c6464049810a02fc05b401387820dfa004c3670719001e0678dae800b37140098007000a35a49858048800b004c6e2811f0af2001438f800707b2491c2398531046a002468a88c103c607840f981f503de0a9c6d24235823e1c7c6e2857907b2491c2398013046a230468893e91a1908d60098dc5023e16dc2bc85c707de347c0b98dc5077608d46e48d9b1ab108d69f48d53283e35aa004c013000a14c46e2811f001215e438f813f00760f64923847300a21bc41d48d151182078e0f1870b0e324cd46eb8d5f283e35ca0f1c0131b8a491c239857907b21c7c2db85c707de001468a88c10a62001c2a6945d281208840f186a52545078e6b78d2d241a375208fcdc52616001400985351ba500266e2924708e61c7c0098717011600142bc83d900124cd408f930b03c6555429a8d5483c7001400985351ad9047e00280131a0233fc298941f1a210016009871f027e00ec0038dc50af20f649238473000a4c2c6b481e3046a047c394872b00123424a6e8d0c823f004c6e280052616001c6b4811e846b078c0028dc50af2491c2a49119219a11242558cf283c7004c6e280052616001c6b4871f027e078c11a9445002637140038d690e3e04fc2bc83d9248e11cc38b80090222342c146829327da341211ac0131b8a001498580071ad21c7c09f857907b2491c2398d13001251120f1c0050f52376a004d1970e2e477c04e40058b6e00140248dc50af2171c1f781e30e12002411a8051074e150a384c0070a9215340f081db1b31150e009871f027e3714923847310da0e446b795551ab5002600493e0846b37141dd80131b964fa46cd8d0283c7002400293e11ba100266e98dc5248e12e40038005176e29ea002cdc500121acc00240098092371492383bb0a9216442ca84ab03c2080c866800900261c7c09f8dc5248e11cc0cf941d0e520e9c38b82348013012438f854319f236dc6c9800903c508d638f8dc5248e11cc6c894951b69078e0248013023f1c7c09f819e8093001c00980d1019e36a2003cdc525da15e41dd80470b8e16dc08f83ef01ce0dfc0038d4703c6350402481f503d234f4a238d3a83c7047c6e292ed000e16dc2bc85c707de004c2a48b831af6217a024c013000e371497680491a7a050c08f8cfd019200e41dd837f1a8e078c02895ac8093004c08f8dc525da001c67e80c900720eec2db85790b8e0fbc1bf8d4701ce0f64023956902ca345c02a804900b251746998d410e1604ec9a2400783c637141dd85b725da15e42e3811f07de0dfc92380130c9a152431b80070192030c6898cfb170651ccab48d0d1a0e08d415b8d0b0ab634141498ba909721c4a003c007002604fc0f1870890bf078c6e283bb0b6e15e42e3811f07de0dfc9238549223243346cd8449095633cc6ad400783c637142bc811f0a92346c5cc80071a1a219488c40079a362e6442f8013027e37141dd85b70af2171c08f83ef06fe0f649238473008e2304a2e809d00f6001c00693611a3e05dc64d80551b36450407e8d6a9937152464d8b831a31347e6e285491a422e0c68f8d6a9a4334949f48d2a9a3f15245c1920d1b91346e6e283bb0b6e15e42e3811f07de0dfc1ec924708e6004c0238d13118251746b78d2d00a648346d98d039baa05dc6ad4b9980a2004c09f803b0b6e37142bc85c7023e0fbc07383d9248e11cc1dd80470752217c1c886f126c21c5c0068111013a0a3467f8d8f00aa34140b294951a15217e2db8dc50af2171c08f83ef01ce0eec02381f503d2217c68594471a0d217e6e283bb0af2)) (q (ReplayFast.packedGroup 6 0x19c032806900d61b242f493e70f8f0194035851308b601a42cd886b10ba1f1c2bf88728f8f010402280470f8e407470e902307ba20f23e3c1b7111e221c446411f823e3aec75e83f71d71144e449885f290612e401b8065003e01a403587c7127e241449d868d23f2144c48d845512720e742ca84350aea12c4853838b12551f1e01b888110be520c34691f90ff21f1c45084e511511fe648184e5123d1f1e034806b10be1a34289859500ca520c8fc84551126011c30187f91216255c4aa83790f8d144e8fc801d003e01ac30285128ff3118442f8893290601a403585950962230c27a84e5122624243fc891091871a348d086690dca4a7c2da83490da1224e42f84b9126e520c48784e512a5217e42e806700ca01a403593e510e6217c435884b0afe19bc9ce85ab25920c34415822b1041217e42f8891806e2202445c57f0aee2602443c3792365217e3f8891c90ab007400f806b276e160630286930a27493428e839b246d00de01b85810a0e144c4394581904220944618581110e00dc42e820d0bc206dc42a885e910f234413288868b03230c415806500d209dc01b8043008a16048028efb05260a5482a905d06920c748e790608b032174032806904ee01148904513918600dc412806700ca010402280690d36160417688d504ee222c18e851312e62244466826505a641347fe82291c49144e41286570a26224c13292fd110d224e03480670d360bb4020804511a2224c0db82d3200e089c70a451380ca01a413b882522a6205c3dd80670d360bb419f86792706234444982d30a2523562c084db104a0cfc01b85eb0652548ca028263043221ac9c188f68b0300dc683831d0b0217ac69545819a0e00dc4128601118619e4034806b0d36166c18e858100ca09dc47188df0082011432b85d50afe400c9e18e2b20b60a3c46a458191c600dc1318581104a099444448c3806e20943008043008a0c9c1958d1f05620b4446186791116238c46f88890cae17542bf82652785222e412833f09b623ec445959711ed230e01b8cfd10e522661ef906290cb0674868485f808a405418e88250c02217441b885f067209f436b85830cd219dc3a5485f904a20dcacc887290ab010402291f08fb7019c034859d8fb60bb42ce47db8086011414782911de516760218045201a0a547814037806e21ea2c1c27d262d144e32b80450a263ff42a7869e8b030ca4a9145078cd24b2201bc0370b0621542c087db0b3a472c132850711ad16763ed85810b391f6e4128581106200dc2c188550be60104022833f0a0e51ac131830d0482222c26d8d211129160e32f865d126d141e28388550bae17cc020804722a620643e594f10c31160628385811a3e20843ed8899062a160a3edc8550a0e160468f8821006e175c2f987db11b6230c342833f1a451f6e42a85070b02208413287db00ca01a413b8043008e217c77c847720ad217e28385811a3e342c41047db9a3e0c342c1c0370fb6229446186610b051f6e033806500d201ac32f93e50b0721543928805216a454c41845818082011410c831b2519141e283803709e224b2283c0372356241227ec33917e90e4618d8240806f0e4401b84e909de25321c8c83d006e21542f986d300ce0194020804700d201ac1f58431072213f42558cff0b36194c0ce885f0a0e2564680857f2315141e2eb8043008a184c78d90290fb60a543798724872301940358037008e01041f5845907ea11cc0338069072219ac266859b090a141c85990a521f24acc8564507806e2154033806500d201ac4ac8d012c6e462a1c8c04700820fac218803710aa175c67f84ab0a0e57d42b983908a0f21543ec90b52af2250c27189408723011c021803719fe12ac032885500d2010403583eb08b20f3c1f885ed04ee16d40228bb708e6019c00d88650a0e16042ba8583122a15a487c84111c3640047778e8b0196012c1c881311e91219642a80650a0e15d42a789150ad243e4432491592c6138c4aa4865808e428a283c95f09c6254a01bc4730086010401b801f008a011c034806b2392129c25c850710ca0fac2cd8431089214e4626839b2166409c7208f19214604fc85581ef01925092432d1c9094e141c25c8855122a58dc48745078082011c4328c290a0d215642a8d1b89d2255a42acd1b1a4a215449d891311a2224c2f689730bba34bc69686790d062a5425589469a5f22cc19f88e29a5b19844598601296a491447d830d1a570864a024bf584262fd268dcd2500860114449832511c60ac41718d1a9a4b349468f8d2b0b3b22b444e889b0cba1672695c5e50da61804106883723a234a6189861a9a4b179447186851166234419f86011a471984ad74d218086011418691d5231d347e0218045033a0c648684923803a248c4a3957d1301346e0ce8043008a2a5426d8d1921a223ea68cc3250632222a42ac4e710a9345e13d8cfa9a27437485a85050676189a688c53907d51676342859c9a1f17cc30a4cfd8086011467e4d0d809a0e4227ec4fd128613e44a044fd89fa14244a64d0b80ce0194034806b2211342634290e09a0f20dc26d88308a2701040228047201638bc112904e8a0f1b4c28385129a0b19bc67f497b92f615fc4c74d0192b2138c6804d038af625ba680c9570afe254a4acd38114fa26442718958968b195414a82931689) (ReplayFast.packedGroup 6 0x3b3200cc24d112220f42898043008a093c00d916f07fa007c00c88bb114222bc2eb8169116e19ec78d8b45205100661fe801d00d2224400d916f03b60a5c00c43fd9122006c8b7806900d6165214bd09504ae412a00fc891003645bc127824d1056007c0b489850aea25da0b4c01b0806224200fc9110aea243a00cc01b003201940b480b91d6a00740348891003645bc0ed801900ca05a405c883d0086011474b8e8d1c9a094414a82931d423ab41aa8ea68037006403281690172144c033806900d6007c176801b052e249c4c888cb016625ec2cd8ea6852f006c03480671122007c17683fd068a00640328169017220f414b88f1247e23f214bc24f0bae006c1fe888d1079006e03480671122007c176883d07fa09ec00d812d068a0cbc127801900ca05a405c8513117622dc587889d0bae0b4c18892411d5205fc7b1401f907a0ff413d889100ce006c0968345065e093c00c806502d202e4289806b003e116414b88bb114622ac44e86610bae10ec1888f85248205fc763429791220d14127824d107a144c14b8917118623ba14bc06500d605a400f8459052d007e1fe889100ce006c0968345065e093c0b485810962007c25c86a2803f05a4035801f073a01a445188af114e0e2c09488ad0b2a3df2351c16900d6007c1ce883d04f6144c3518a13127226244a286bd0fc2117c345876719f625ba351c01900ca05a405c85130d46249c4a480b3071604a472f46a383a21a242fb883d04f605a435b8661112623c447988f508be50aa1fec891068a093c41e851311d2226c46188d6849f093c1fe88e2849f093c4b988910ae621744458a95049a244c201c041008e5314200c5b52b7d0ff64598891049e15cc42e898103a21a24289898f12e6177435b801d0032006c0b4801f124a20f4197834511f6084c1fe87e0849f144c4c7801d0032006c0b4801f124a22cc448883d00ce01a4035824f0b02076c1ce85951302100454a8403128e14744ab88e305da143c0e882d3206d100e33d883d0cc2010c02287a307161f1478990210ffa0a4c3514401912205a41278581130201a40358595003e0e7400e8019003624944598065017212c44a3838b01663b02127c16900ca01ac22c8047008209341f58912849b05a4422824d116610d42fa85131176178c1e3806500d605a41ec8455112220f400e804500d2100c27a8755049e20343c687cb0802184c1c485730e9a16bc0ed88af0ab63fda3aac0472141093e2f186610d8a0f84127474d8a9e22b2201c24d116610d4032806b02d20f6422a8891003e49341ce84031f2e42ba201c01900ca05a405c8ec6849b09342898d1b131d093612683918a2621ea126c4350bb20194035816907b2115441e8043008a011c35b8661049a1b1412783e120360a54786424f808601040228def052a3862126c4350bb2180c1e3806500d605a41ec84551122006405c801d00d22034402878d0f9618643098573049e100c69383892b2216bc12681db1d25093e21a85d9003a01a412782532b22075c6cf42978082011c1f541699122209414b875502d2098c41e851304ca21ec2eb83910c12223ca6243918bae18241c88b9711f90e46809839111290a5e3aa81690ec60a5c1318513117609941c88896852f1d8c41e816904c6019c00d8889068a0e44a2588850262229c18a90c710161d3441e865b0d36019c020806905da226c13d82d302520a5c1128df891131d5400c8065016e1d8c0b4826304ca0d141c8869b107a019c00e806903ae0bb444482d3067a22a21c8c041008a0e42461c5d7172d1d8e41e865b0a26230c45d88ff04fa0cdc62e894912b619f4285876291871d5441e806700ca01a403593e50bae230c169801d0cb61a6c033806b2a1a223447c86932afa47e426648c391362e5c46b48938bae223619894b48eab224c4468a950a26263c459816907ea20f403380650032007403480b703ae238c176827b05a619fc454834511f60c443f08db90ece1d5449148a99d4a094c81a489391660cf4471488da76a259c28988a9131d05a641e8169111a224c459834511c623ec18886f713021a4c8fc89671153138c4ab489382d220f444688250bae223e19794b5068a20da446c609252a2234346944b00ce01ac266488d8c124814a25806700d6531426641698c12144c0b4888d298a232a446c513117620f4197834511d2232c47f827b21e6084c62e84f512b6252423187ef0d1604a430fd53509161d9a0b4c513131e144c45d8067003622342908949026205a4474833d2c1105a6289895b003600641a288e911fe05a430f488d8a2622ec2fb86090dd60cbc1a288e911fe221c9268988910f1a24a6f4581803a007c03585808fb74e940db90dd0e95167601b88bf0ae615dca9588ae8a27571c41e851300ce0114034828d110e16743ed901505260bb483847db910e0a343ed459d910e0a342898067008601a42ce8f06910f144c865486ba0ba38b411490048a270c9c289485f926225aa42ec01d00d2075ca9546f784261bda415c88b1a051f1e33292a88a270c3419487c70a251fe634686690dce16d436447c791221a3433487f1104a21744158837104209f42f081b70e9643748dc88308d8f084c10788848a27144c68283290ff21b1c41e851300ca0104023806b12961f1a41ec06700d6019403493e68ff3))) (q (q (ReplayFast.packedGroup 6 0x1eae0e681d70fae0cbc966459397d61fc44158afb0fe22bd435d854516020c7457f857f120a2b742c98ae908c21eac55f49058fe20c7457a84e5273a2ba2415c7f11056338442d8c6d04be13946584903a1921b3c31d92da90570c743f8890310564e743678cbd0bd231da415c903063a1fc4415939d0d9e32e42f484e518e920ae2bf92bf0f6e1aec2f08545063a1fc49ce86cf0bd22414230882b09ca2f52482c6bb189e2d54a5e928e92071fc46748ced0afe4afc8d687fd29822fea480c07524d923fe5578313170d23f65888335067e2c1a47dc2050402090247cc2b30506075a47bc0ed23111e0e06b878291eb19e427c86d48b4b0c442d247118be646f4a66881887bb51341ee8710912f0c6444b472b83e61caa479c35d03fe0aca473c3b30822521a45cce390452405a434c32713c517e62fc8ae290b70c7489d48538b6a1b9241dc26529f5155605580ad00524b2a14dc8630536155443c483584f645da2aac8710aaa254425c84e712691e6628b90e48aab218c14d8871106a22e44c685d50aaa1edc3cc94b311cd20d641a84e710a520d625c8848903f1acc1b2429b90e2141c40f8835061a0c9c18e829a906b20d49ce885309ca212241ad48310750a6e01d8869106a20a442d857504fa0a6a2aac03d007e15d42aa48f183ca0b04477c29126d9006600c914e91db0064611439780320e5a474c019299d239600c918c91c700648a848e18032522a46fc0192845237600c90b8812b006404a48db80324e1a46bc01924b1235600c925688df006423748d380324602468c0191e79233600c9194919700648bf43d180320f4245fc01922b522ee00c9140916f006488048b3803243da01ac019006901e600c8078915f1b0c0b14899915e0f8444c48af9c520f6c71345fb933a26a42fd89a284e300e411382708447089c1118de2915b38dc11290149157192c9e280048f571eac41587f491531b04ac24837a40e20da3f4c5450cca09ec3f448a7a8161b42452c019077e45ea451d1e9031605e47a1480986662022450c5fd2b5522762f095e48fc701443f1489b867a4a92201c15508051c260a88708912f0a048b3437787be0dda17dc68305f51ec619b87b0912b193c61b41a9807a06a2323d55d153d0a6e2f0829a835b191c0d6471380961c4a448c147034917ee2fd9622911f142c93f488d86622b32445c47906d9042e09c810a852f036c14b4009874a0022033c28100cd222606c80b688cb1a548ac43cd88ca0f32443c19d24d522160ce925e8567067415942b9833a0ae215ac19d056922060268f8890f71a4cafe48738d764a8242fc19d2451217619b953490ab1754a6c484b864e4b72422c5c316c920f62f891c6828b06740a247bd8cca1ef241bc3432b9920c632b92aa9057196c9d648258cae4e3a410c65b25f9202e01f9424900300641e182072329042e076810a8fc703446c547e18fc23f9c7f881911d0d1f863f0909302f23b2a3f0c17d02f63ada3d1c31513d1169637990c104fa4dfc2d282f2891f118c24792a70f1a1e7a3b1c6690da11d56ad191d320b11d363a684e323211d3649784ed12b91bc62da85bb08511b1e23b80ed02724d42351c1430d411a7e7bd83f91f01108e224920b084e4a749a9441b8846106c2e842b7833a0ada31cc49924f1128e0a4812d0266128c9b8459da1d6108ca4245978f1e1f8a1dcc3f107de0ee42c0c0db08b1144e00c90e689a7134c1ef8a228807457c26643fd82a21bc43844391953628b42748a70852f104405c424fa61a02a411e8088849b1b0c140913e843701c4ab3407f819201fa0d6c15108f61c220b2c5f50f961e3421a924880d71eec8ce867f05a61eac164857328a501a6236816080cf067418f82b280cb17b410d80a30489011e21f8435182901162f58241048e06b40e34043803201e40b282070d69010600c80e7012a059435a403780320154400401f833a0d3c15882b503fe06bc0e2401d807e0f741d59234803300dc12680430032093c48040198032010c13c8639033a55fc1aa834900d200740eb8067003e0934020804500d645bc2cb883104fe227447e8d19142615dc0e88e211ff20894817404380ca0e4414b830d0086139c20188dc8087011c0218019033a55fc327848310950a5e032829705a2007c1c88037238a202c40287bb21ba0ff4289921b0b02167442a88ec8b3b019400f8391238a201486e851310161eec14b82d100d200740eb865d237219fc2ce869e8b0322bc8dc88e08a27019c45b91b911c90ff600c80670722067467f885f09da236c8dc88a4852f019400c804500860ac4192830d0722007c36383fd052d100e033829910e50ff600c804500860ac41868069003a075c0338391003e197401b806b066e22fc44d88b71166166ca9591c52a9622ba14bcb5f05e5019e01b888100320b8c8d78643033a019c00e806900d61ad42ca94a710aa493424a8c9b098d01961268836803f093441b8019006e019c0328043003a0114034806b115a0a5c4be8325003e075c46f82b104c60cc416882e3298e25cca9585f7110e25ba14bc821052e00641fe82e3235e09e400c8391115a237c1989301193624da1fec391062622b446f91b922f2203c362865512ed0a5e4698390849f09fc476424d9a3e006200fc01f003105a60b98dde803f0c94a91401b852e) (ReplayFast.packedGroup 6 0x4cc08794290b6e1b22087cf63275e3d2c49193af1dda058c239869b021e107c2068f431db207b414982df0eb61d7c38b808b1e5239443898f2c924705040a18ed0821f058c34d810f10db07b47908f1d1e523b3c79580cf052601441d2911a821f07b4239869b10da3b44077810e90db07b42398f591eee3b647bf80cf00a20e944364881930a1a342a190cb064e141c34d86bf0dd248241978349069a16fc8d09225097e4ebc44581010e3e50a47a48eed1ebe248c4404985930a150c2ef852521960c740b190931f960d347f8927902d63e224c2c5430bbe1494865831d24f23e242ef852502c626124c4cf89057e41ea4c2c1811f951ea63d48f5692cf3ebc76e82931f41223651e89bb111a27ba4acc27d12cd24e618689590f7a29da492c43f127108ae4db8a15133208ac508488ba1964e049d5888b064e0dd4002831d0d7e249435344f9a1960c9c27c89d4930316d4895497f81b201e24bdcee51dbe05ac76c49738a4a148c30494c482cf4cdc0b3492d941e057453445df925a177c667850b19b5256618689d110d2274c4f495d913291b5e6f88e310526386a332ca4b07b24ecc4ac866528c217cc8d886d68ccb19944d3495995ca2e7c5f28cad0bce0cd44ac46d7a74e1f6485a86d70f2a083c55c4543895625cc2a1869121960c9c18e830d0a0e19a44ec899f141229442f3827d12f6295c19d897d92a629324bdcc5d137a28cc19b95f9236e4b424b9d48312e525deaec89f092e7150c2558a1e92df035c06c836292d70f3c303842892b700a41454665abb22f8a2a1d0cb064e520c2a189d509d625aa2a1c96b09d61a444b9896f0a86256c4b5852d2906289c0db897718ba199451849778a5a114450e843b204925ce86583270a0e072c9d782e9234125be4b594832bcd150e4b5948321960c742a1496b8962520c51284e514d1259e13d8bc092c728dc4e0833725a246dc9d2495fa18658a24aec05703fa01e24adc4b10a0e269426f89a292b306dc9d289530ed245e433b91ad103a4b5c8988a5092af0ec4ac0838692ab4e7450441af835e07224a9c27d0fb70c3c3ed4167a496059a4a8c28902c1177e28885de929b266c4cf893789ca268a45ccf0920fe405c45c8936929714444a4c519146d251e284850d1469251653a8a5913ba268c51b897f1419250e5b38435168d10ce21f8433147d250653d8a25086a28e2310c1f50286188416f493f84fe57b249dc33f136d24e621a8ade8f8f29d4506833513e91d3e3e3874f217924de14a89948a9f269c18789e0845308a42a789a6926b01c403b8276926338d48f8906a808f011c606843b180924be7d68fc70c223f32111c2231d1208946f3492d8a0a13fc27d8cc6925706240c78f32924f14cc7c2490986820d0c58248b7867a1f5e19b834317891eae59a834116251d160ee88b70d1e16341da85688ccb13e419a89ec89f313e440a86650a0e43049d2899a8ccb13e440c866504f61d145de91ad0cd20c743688bd1162a16d45e687ab12122f3a3a2c50715691996283866523fa2b02332c4f90cca28ac40c91ad23fa284c4848c0e8ccb13e440b919d103246b4334868f0cca30446348593063a4afc3688bd10ae616d48d0856b05a207343a246658bb61a3c27c88190cd219946078593063a17cc36885b5167e099410695308ccb1a3c27c8817233a20643a091ad216a19a448b92bf061a15cc36891a10b6a0b442b581cd0fae199458a87458d0a0b22332c593164d13e614689270e8a13e42c9892d0d1e24ac6098c0f21e231742a2866509ea302c60486bb123e2ef43eac68b0fa924ae347866904fa0c3c9d290dd122e31a46368c5d274a1d9c3ce90dd061e09f433485db242624ac62c888f18a124b627c8927125e09f4496492f8b2630445098b2704ca08345de883d181d24b627c89270cd20c3c9d290dd125a31cc637868d0bb6484c633492d924e4e943b3919d09f21d144968c7518ba2d04629889b17a124b649393a50ece467486e830f09f21d142ed892f125a24aa497cc6d0aea4f42496c6690d1a31749098c5111362cfa495c30f0cd22f5434692131799245e2f0921289f3245c495868517a22f2427c96289257245c8988c5b09f24ae45a0491798c217cc5e586850dba144462b4745924e1d1461e891717961a14ae08c56922f31842ed86690b263194606868d04fa0c3c9d290dd2426317a3a2c9270cd2245c13e830f274a43743a28c430bb624ac623868d242630fa495cc430be656f45e34745924e245c515843b0bea26e42ed93a50ed21f2c3a24917922e24ac2c98b27182210ec96887430f1e49f4605492b8bfe1404b1486dd0d0a2f4248bcc43180a245c2c949278a0e266a245c48b10b9249601880330515248e491814102863c241a68ee2924741cc77f834d027e3f6a440c1ed11023db47bd8ed71e7e3dd41a583a505263d5c16f80cf2239247e5de827b1701247613e94e492371984188961c8c63199c31849178a0a58a248ad00f20de0a4c7824913850607123a9c27f177e05743a94911816639d23f7c1d10bfa0cf4109827f23da1fba487c0bd017600ac03781d68ea74aec3a9490b839a4532484c575257d164e12f884b04be216c2c987f1174e2e4c2728ba0920b0b4c33f86a08b2747f42c9482b9056075a3d5c68f235a1d0495f92910f5620ae0fd81fd0d69)) (q (ReplayFast.packedGroup 6 0x21b643681b3197521b67348f1d031a3e6216ece091bd637dc7068e0702720b040f3829305b921aeb02809a906f3de47ae8ed51ee637ec796814107c2505240ec81d07be0f6c71e481da1420f8471f43f99d460fe483343fb9cb20fec1fb8ec28ff307b40f890048f6711dc686479990d647c445647059c9e3b7c0bf8ed88dbb136c54c44d1853228ca150c2a10c764322247c281091e286431d9203141a281419384e512a9123e14083c1050228441408799142e19544f5848f14361a1435b86dd04f2151426887f527aa2852268c685216a1c143d984d114191e6614087990972283a3edc4e914191ede1be8034891f123c14083fe891f0a04321848f23f2281a247c9b7050228541408283091e493414089eb1426074414181df0dba09e42048a0b0962285c2c891e08813074428a838b0811123e4f584f50a3a283450580b30d1604a424783890716529c50947a783a23a423ccc28105591d5e2738a088e9f28043a5c4e313e91c7e34189f28e270ccc50146dd8dba1bee19b833313691b7614089eb067a26da355c51f288119a61e8913283c705740f14665841e34a2331c5e517fd18c61078313278d17ee8a191528b6303dc97144098166180c8b28c010eae16c4204401980a60062007c00f013500061ed83ab019a110c3c987910ef6465c000942e8bf30d9ca21459f8b8e16fc21445578076500a2a1d4892755141e1c1838108e60f6446044f982aa131a175d1f503fa23e2115c9fd05a62a520d9c16d19f104060398aa4804b06cc17584f921960d341a5832f0456009434691a1244a04042a18327063a141c2cf81630aad167e3d385730d1a0c343348595249a13d436485d30bd217e413e859f05e6266c4d38c070ed117e608789e113b627442a296248b3f4e944a9876714ba27e43ce92848aaf043c93c85730d1a01bc039858f098e47e42ab80bb0bc2167c4fe8a610b5a29ba2f0c5fb1341167e132859f02ba15622cfc96313b915667358f8f02e63c820d9c2eb09f2432c197868d064e0404334831d0a0e1b242e981b289f31fe4175422ba1960c7419389d3004a0bac34691a10ae6432c18e830d0a0e08aa175c4f921960c7417586690157480c0558a0485d719a490184f90a0e0bac49b899a85d7167c13e86bd0cd2480c27c86670a860bac5188a6715160de422f8545217a1edc382868b14050bae10782eb0bb6167c35e8669240613e42a185f30ab229745108545036e4b5c3db86fb079229622acc68309f2117c2cf827d0d7a19a490186670bc227e44f68545036e15622f0c2eb0be6432c18694a922f220743cc459f85d6150c8658327063a0c3428389e90be6274c4ca89db13a21a0ca54833522f2207436e850913b913e6175810114ae04048658507133e0c74504830d12ed0bae4fe90cb063a285486582eb10d10db62a28d0885d7150c5308a990d16141c865830d0a86040418e832725060bac22f8667066a559440a836d151a151c2fc8d090a12083c577436d8d16199c22f83350b3e1a3c4d583350cd2254c54242eb8cd22b9465c94a922f2437440e82eb19661a3c48b8cac85d70cd464e85f90a123292087c6630cce2782055c4e514190096865834905a2150c193831d061a141c33486c90b6a174c2f494c5004a117432080ab0bc2043c1758a1b13a6282c4cc89eb14221ae433381b704f61a0c2a287050e950bae389899713f227441bc827d0e9d02ae86583270a0e040433486c90bd200941b68641069216d4a6285d30a860c7418681b301562a2c4fc8a1113c2297413f8630815756dc0558a04836727644cf897d1411009686583490cd21b242da94c505d20c9c28381cb0bd216dc08082eb05a2150c18e830d0d7e1aac3598651004a131c43683b50ad21c7c27c84eb14ae19945044025a196141c33486c90bd20c7419386bf0b6e1aac32882e902021acc1a485b5298a174c1ab835505d60b442a1830d03661c7c2ab80250fb6289c055c9d512a6266a012c6510ad602ac13c93b3111a0a2c01288d11116006441b488b8156222a446c4c10ca215ac05582792766008ca1b88370032222e44c894d04ca220652884e514dd20de07484310a72237c4a28881143620dc5034881abf222343b4878d24f91c7e86586690d9217a418e83490b6a531438f85e08ad700ac4ad41b38b6a15ac0d9882a90db09e426383b50ad225a449c89a48fb72e045098c11123e303c56085750f791c7e86583490cd21b242da94c505a20c9c18e830d0a0e043c3ed871f13a51f6e38989fd13f6265c4fc89d10aea09f43de4713866a09fc54589b10e2627a238fc99913d6284413d871386f21d3a2f0c9ed14620cd4502410f8202432c18e8a5728c22822080c4b90a86432c4c2868d020246841a489730dd1040608089850d1a432c18e81630a860c9c2838669275e043c4b9832f06961c4c496871f10da17844ef81b712b21f6c7cf8b2d04ca30c2436cabd02522baa38fcbfd02523322389c543021e25cc1979381020213e42708b0913e9043e4c28981241104064c2868d21960c740b193810a860c9c283869b0d7e043c374920921e622041a58349069a16fc22891a1244a12fc9d781012852222c38f8f6310da1c4c496486d92463bb44368f1e8e27249c7a1410f930a1a342a190cb064e0c7428386690d7e25cc291834b06920d348d084bf1116) (q (ReplayFast.packedGroup 6 0x32f433786c90bd616d46678bcf0a4624bc62b93570d8213340a58157015a319c0b595c7063a107c49684790a6a20da667ccc707762ea4ac44b919722315a664c15706c5331e29d934e997b0efc29c89019202133265dd16f24320d8a65ccf1b0c223c5a097c16d1d6d022e63980f30a5a147c29d8539096e04bc1a492791282022c659d31b18cd022e93c8473161e319c05d9389125e315c0b5819f0e521c5c0458ed8825f45bc1b19219125e04bc62b4cb182d60e847c5412f82de05b45c8812f1d6d2e464978b91180e05bc3089090995b08144bf4c9b8b6e32368958f1498ef16dc89580f298e700946394bbd9d022ef40b6816b1cb931d677d847720c9319e5848c6718d131ce62c8f1488b70efc22d4c6198c224ba636c54922ea564a634ce7502e63cca633c16d02d6399a2acc55918ce05b40b58e5498cf39e40bf8f3498cb03640214c6182d63e0a59ecb3d1f59317e0c08eb098b7163c03c4c59897200940794c57a1ea3f625fac88d17e9314e08a94290052029c00948e38b3e10a447183fc98a322145f548f181da23c2604c6090d822b6c40180b70b7600b463d960d1811301e6038fbf02d63dba61ec57513511d7e3af8c3d1cc9313e7e181771e55313692388ba87a70fac0168382812f0f4c04b4c139822304a489d243247522ee2db85c707d11ede0dd82b487a30f443db83728377244c15840f3837603cc534464b8c9a192c45d4c479e823fbc0c18f9a97db19f433f867b17d9310e5e4829505223ff261fc151264d012e026804a987b05dc7644c1580ee305261bc06300be132a614c07100da132a611c3c30b32305603984ca97432e840bb816b1f550fb68b483ec925324a41f54c1382ae0bb2608c07726b5238e4718bea85470ff41518bea981f43345d44c0d840e25fa605c9df14fe0c445074c098c124dd4b094c0782de05d4798459fa7d2167a602c0a3014a5192600c14322352ffe01581c6849316dc2e4824892b32564a144bfd82a203ec99883fc97f751940544b3f8b764a0257dc5b52b19250657d8b3e88672504219843b14390e869fc93de847f0ed41d04231846208fa5fad33b07d52fae0a8874897cb17b41f74be3841e4ff25eac5d50cae4eec9ea4bc99ffe41341498ef8917f22fc3088bc8979b3d6c83782c520652f267538f6102fe3ec223cc47917920e0245fd0511f4e061c74d4373806a22fc1b94aeb95d6544c2bf857b09c63372392c14126c119863308724961f2c3c5e6404b80a2012a5e0c0bf17822b925e8c49526ae43e259fcb3f1da204f47704b91972205bc0b58f5497233ea40ba8f20971f2e4421d8b8e979f0f0c2cd949300e6250a4aac1e103ba25525e5cbcb0276050c7a986111ec12c3e0678b0e979b2c3c06980cb1c1d2e9e01d803d007237b25cbcb9702d605c47c34b979e6205dc7e44929877e24a256dc427076a2e9a554c15704020bb24a1c3b523fd249624a8570915714d4655488d8c6e22aa445c88d1115183e31d8c8c808f183c023894304ca249456d8b9715512f2e09d81431eb922ee08388ba9793152c8dd4bc7926a2f1608084cc9783105422c4111a66a04425dece7102e63ca25dbcf2f02f639425d3c6090856109c1ea839e973f03441d78caa973300fc0688b9e96cf01345b3488b9732222c734818b1e392e8679081711ead2d7e0b5817502ee3ef2088cb5f02212bee09f8afa973f0eac6554b9383da0a4c4c84b8187620da48854b6780a2013c7a7416982d605a25afcb5f1e8a0a547ad4b6596ca3c040f78ee896cb07b40fa8ef096bf0a441498f4696ab3a8c7d6817f1eb12d1e7ec8ea302e63d6259ecfd902d63d62451c8a31d6e3f9c0b98f70931f2cf44c74b45807650025a0c0cd01a2384a46fc8df15d72bac53e43dd87560f7259fc141027e04e479b497f80a625fa59ecb3d02da05ac7224b3d9da22cde0bf8e48911b222c446817902ea394259ac4832bc2438c03c4b27964e42c41d490a8964f0ebc1d390ac962b03040668e9c962307fc10282b0961f2c3c06480d11c512c3e70580cd1fa92b965728e790182382a584cf9d1d0e05fc7a14b058366263a580c17302ee3a7a57fcec702e63e1257dc14302763b4a575c57b19e1237e46f857f2bd12ba673c8f35031a3f5a572c0c901863792571c3c309992b7e29a906895bb175c32a9138959b3eb47ac8ac1830641aa494c92908b52afe2dc85cb07dd2abe8e2865d26051de67818f631c661de47544aa5827a3b6251ec1f11321289e7e38fed02d63e124c8c14126d60b7a4c7ce471db605cc7674943966e250c59e498d85de0c5a025c04b1cbd031606280cb1bc104ae076812a930b490c1cd837186e2120a4c0cf8b02e63b323bcc07d10d51d7e0bd81731f0d1c060288d80801700fc16f875b0ebe1de4005870092fb038422d44a1894204d24bbc4e314e9258e1da849d029613324adc155289d23ce17088f292b30a8c1fe495592aa25640f981e5207125664aa902b03d2414a4aac1e703ea07c48174953a076079482a494d8356445a4a2c291052a402249cc291062d15e62bc8a18926f052c476492783ea557a491c773062d247e11589e2922f0a2444a48df952a10fc21d8c44915b58a4ad18c1c91330b5c350488d9e4e3e540b98e6e9117222c0c2816f0302394a445cb9902da05ac72d41b390da06cc0b581711cc5) (ReplayFast.packedGroup 6 0xdcc1f984b929c6455478a446d868a228a1f9c3730a720fcc2da912b26a610b625c8f1487e70fcc0244409800a32ac5cc83a51b8d0fce809816287a7030c0648de8872b0b047bf43779d7e05cc7bb4047835e011c5a3437380921a348f7958e85bb0cf42044231886606be57f8fec81174bcc33583510d690126024808b0a3e14ec29c81af04621b8436082dd08fe0fac98d938b18cd0b76626870885173f747a182c11fa508ce01388d08463022c0d781510a7214ec28f8049046208cc98d83eb048b11fc2444233a716222a118c6c10d1a12e4a6285bf0e11085e30890a0835f49e4045853b035e147c65941afa4f2022c024853907d60eec28f853b035e0f4c0ddc0bd18cd02d605a8a46835f0fac92183bb09720df4489949302d30e847218ff31e36141c7e641118bda08cc2e840fb827205047b1408b8116131401294768143310c77b828f1dcd027e397847f07d5022e02485230c121b0466786e1011620dc04f81510e5e11fc240894311c64a741f5409f811620dc9ab80490a460f3c30486c1013e0efc5e884cd029602849e683e7111a183c088846d020d028604580490a46027c20a83bf099a052c201847307b2263c5848c6902d62304700409f813e022c0248523079e1824608929d08524d5c49b840318cd027e045840318224d5c0248523079e2f9413b9279179e01fa045cccf0dc2012429183cf0c121b0404f938b0116103420a8671089602841f380fb022603a423f84bf097a19ac2aa81110d6a018402b83f282234d040449255042e0dca07dc6c1271612fca1480e99a3a4e5a050c47f097e12f43358929002616f4a14855501f60ff404b86b505060dcc4ae806107e5022e23f84bf097a19ac1e786090d820fac45d8c05283250a42aa80fb07fa10a435a82830116028204fc4bf0cd6333c37080490a460f3c30486c101d2105422581a5013e49e417186b502220b8c86782b106ca1934ae9948e822312fc17181a5051a1a6c239834b131e156451e8be8813f12fc024852301d2112c0d28415097a19ac66786e1079e18249c086c1068a49e404f816905d2144c9f293e7022220e20b4c365008220e44178827022321fc4498832813f12fc0d284bd0cd64e041a4834b065a1ad42f694690222174411981af013d04469b2864a813f12fc0d2898f097a19ac35a895d27020cb42f6822112821a6c23983d9046217441228111051603ac086871b0e1a027c16e81691c0106be5e080c5819e0312088c5bd0b924cec49440e98cd6333c37080490a460f3c30486c1037649e407482e30d6a044486782b106ca193414195d30d4904460dd9279022206ba045c06f0b1e022c05340a191661654050839511d106be0248523199e06ec93c80e906960b8c370866b0d6a0a3434d860908e61b045fa82831056319c20f83f303c22d9c587894112f62d144c88a27074e41da074c3450dc24e0466d80e902234a7463340e9868a12f433583cf08e61b045fa8be50ad606bc07480b701b20d94359807e81d30f3c304869b08520164074834f0d6a10b44a08b9312f6044438e876117d20ddc0f3829105bd03a61b280e90a25336e1e786090d820cb42f68be5253a08cc2cf85d0837712fc3358ccf0dc2012429183cf0c124e0436081a524e60d4c1a8834d00ba037406b86b517ea10a4399839519b606eca3488e099b74ccc1208799134a268c27189ae999f563c346927908060aa2664d50117521b9a65ec5ed048d32e67218f1b1fe623047e64cad9f163d643088f8498bf184484a42458bda085c1224bcb81ca03749a94b939ff63bd45c9903a97230b8c15944bb8976317c73044bb830a05fc7b543779d5e3da40bf8fb88093012425d8b9121960dda5c8c4bb1e29243e7638fc702fe3e1225dc04909ea4e745e58cbd1722147c29d84bb096e243c93c8cad19720e42656c35f195a222a65cc345144e31ce6398a2f086a290a639c65518e632c621a959c98e728844f68a05144626e433e827f10bb118c42e490f86ca0d8437086e3273201fc6339219017a243c01694110ae131869ff88d32a05301e25c80f2979712e45c8c049273a03ca2aad429053e0ff2021c0df0085022e016960c80ff315c497816b144e2cf43088f8a809301fc29d851f01164e2c024834b21d6222a154cb351f3a3d0c0c08fe680ff022c6398151099a457c91e8ae3271601241a583a1180e3f947a081811f390126045815118e632f436082a90a5a147c29d80490786132c65d93f309023182024d38b02a22e4426583bb00fe01242aa4b91a71611fc659807f98ae24bc587807f232e1ca40cf8b9106922f2a03fcbc7103a01fa636c4810545318637082a28553022c6398cbd182231b41544bc79c5a390c3088e3e855313142408c1102a21b0415184030dc20d8c15482ec966b2cd47e081751e652cd60b79238906f018c02f84cc8de332e477d408b98e6022c37884c50a3e20da378c6f10a3e022c41bd27921d6022c1ac834b11151bc6639808b01e619bc36485eb178d022e639808b06ef131429d851f185249e405d8c66811731cc045866f0d9216d466786f126ae30441bb86410dc2332459a46f1997a147c25b898524f248eca498c57196224ba1bbc08b0cde1b242da8c73199e17ac65e8bcf125e315c291883724f248f41da86f125c20e840b58dff06ee318241bc08b18e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1240779471012e058a077c0c7009249342c8943f080614b4118815501dd031e11980492412170c2e285b5000243cc2ca929f069a03740aa81a509720fa4063829b0b4200b4a7f429ba836080c013824a818f08cc0aa800101ba069402490f30b2a48242e1929f06a216d41f4924d0d360a6c1ec823f253a031a119c001004a03740aa842d0349031e02584c1097214b43788b2701f60e54063838303c208ca372c3fb21b63962220cba927b103be000931b0092493411f86f1072a03bc239847709960eec852861120c903be3788395125e03bc56684410c2207c483e44418076012c59380fb072a031c22093608c97303c2624595877e14fc9aa43ed9466290c2738a36818f0fec3cb80c701a63a8a0b4c3fb1062248209bc3fb018e1c1401d804b0e0a110c3c980fb0dfd04c69ab80e10a81000693c8000812f0d1418d926e80030124000809702d213142268595249a1504224823f0096575409b95db0a5a16441f6875f17d2244c09881f507a632aa226c155287e192c265416980920004226879102d216562a08449240d05a622687910002025c024924d0b224d5c2ca80bb016e489c37283cf005a2ea463d81688f23113404b8049249a1d862c8857c889b00040248473012e49342c883d9287e08c49a983eb047e4b9c37583bb06a64d3c5e386f10a5a11322cac609108915f61d0875e889b22fc593839507f6110c3c987910e32465c99a945f1ccd0fb601d80391be5000693c80008263161c2be8a8e800301249268097000208c487883ed11c6113409880b7244e165461183a111d1165601686410c665292098c049249a025c000823128820d1409843ed8092493404b8001046243c431f854107af4d5c60442318c1250fc56d80d7016e00b41eb960e80030fb40008901009243ac2a0823087db0124000924d02aa2404875823f012e0fb426583bb106d0fb6024800106a61ba4926890121d608fc04b8ba906ea1d82000c049012e0fb42628c2900025754ab085408003012404b83ed185202ec262852d249a308c60a8c37047e0554a1f807907760002269c4550a810fb6024924d012e0fb4269821b0b2a02ec392c34502c6319a269c3ed0092134c1a28725240e04c23afc75f1d09244e7a18ff1031a3a1a392c07f24221562269c3ed0092025c374836106c618cc32081572bc213342a08455240e575c18c84bb82c6222a1f6c049249a08fc04b8155287e100c25b859103464b9c1f6834506a2058c239872487db2f1c239924d0dd21bac31985b50d920e441f691d9297e058c03c81df0dbe07845e388bf0de22c9c1ca801b1a1a18447ac43ed925e0fb425d84d318e524061df962091d32e5c62348e3877e2402000c6f1178e0e5440e83fb00023114620857b2149237e7628f8302fe3f121f6c3ed0dd122fe0658b148e4b2f1c56680cb164e1bc449780ef0aca0e5445f81f10e4922ce83e861120f122ae06d8454906f20741ca83fb14391d861ca83fb148228ec5f6883087db1bac32192ce872b3e14857818d1d8d06ee3688f1482cf0e54822413182c61b8a04bc049012e43cc9048167080204c41f6929f068a43cca7f802d2a3a06ea399c73315d103160628ae48263052c098803129fd0fb62e185b50ec2437c4ad83ec8ec314fc9a947339602543c7ab404788a2011a2b5c13f02763b62244c3ad0752426a1dccf3302ee3f2a0b3c097009248242da8c8c813f1b44079409780924824879868d0d8212e404f83f302ce0a040b185c30b8a16d41f8884507720df402e809711c1059e0249209013e1b04346866b07e616fc94f84890602059a244c04921e6482404f86c10d1a19ac1f984bf0b7e4a7c8d4848906a24dcc2b580bd0dc706cc634886c8913012433584b9013e1a3490490f3249a1ad4399884482cf1b040b343f38b7e4cec20041c59742546a04fc049241216d48958c06809301240e280f725c612240e2815107e6027c352c4cb0e46192a04fc47f1a22027a339c3bf07d515560a8855506c919c6442816288db20743cc8ad315a22ad456b82dd154510a63398fe086e705444ac42a5854a080c99941c5838a4a741b940a181422f221b9c04923de0dcc29d8049283e228a1b9c1c506e60124262888d091249dc21483bf26aa182433894f2885311b4371848924ee0dcc262888d18224d5c024852324d210a41da8943198e055c338827706c919c62f6910502c511b61b984c509120124a0f8cc90776331c45141db8ce2260446f81ae838b0dcc024848908da07149068760838b012423681c50a3e48420e2c04908da4834244837307d650342d783bb198e507c2628c1124ee13342398be5026e055ca5f916b03b607140758b67174e2c9c1d090b11fe62d04352476187d62f3c370851f2485192e1dd83ea88db0dcc02481630c96507c236472f93023fca370c3c329251ac6593941d0de11a964558b65021a14d46bf44898912058c02446719fe6237c7f6464b8a76100a244c4890a760d1428f8049283e48444514595a2de0f0c8918cba8a0f384c1ef8fec89131fc407943738092058c02483f3010e0dcc25c85390d1a1b0428386b109123134a76455998ae26045a38611035d141e02483730a720fcc24480870d1a12e462686c10a0e1ab4a76450780920dcc29c84890a0e1a34a3d86b48a0f12e417e9147298a53fca8044898092) (ReplayFast.packedGroup 6 0x14c453e95cb10d9231e1ca8177195922fe24483e924ca549462b86750a6a3e140b5892f02ea49a4848448987d20efc267815502ae0d8c0a59171258649a40258415091122ae35f866f278121ee418887381fa4b8a23ec14b093e0fac55f847d278121b640e8c4a906f4e043378451106e116a41dd2c110761642429c47f0b7231b424b804a908b1644960934b107707f48a648378d92036c874483198ae24bc03f817109320e523fdc7fb1472143c53447fb89f6140c51b47b78f6e2a042888a688f6f13ec2828a74803f0d2c00f47939d5639f20d9c1590365078e19a81e28f23177455747618a1e57223afc333127d167e2ed883a8ac31a1c2b0444d8b3e1132320c51f2a5104ae09c812a8a87080c2a141ad8c8206b23a6c5f72a61180e301887a80830efc02047338cae4c12395c60310e50076066801c8e4b034c395437f8cb60dfa1cbc697072d1c8e36188dc8e0b361c6ba81711bb1129617e8362882f3f4c7a881731d310bd619d82f487d3009425594768223317c84840898112044217ac95f05e90f8e7f592b31fd10ee61f48b4f169a2d4a042c0d5010a0f8c9aa841708220ee425246a58d7e30ec151464b88660fec857463d804a133a306c5c10b9610ba2dcc5b90b960fc22cac66f0d92120ca1685b5076210922bec6bf0cde571c23c84828ad718342bf8a8b26ee2a222acc9ad1332136c4cb45558e9a24cc4b684e7129d13de072845889a71a144e843bd9e320ef483d44cb87d603ca244c3a10e5d11b68308f59057e415222ac0db22d111362e385bf08550fee64983fb0a0a29121fdc4f70a0229d210bd0a5042e41921f4c3e909be13b45b143e996b6139c5b443d78cd61ad21dec293204d0ee631f863d022304440534395a15e4d348354377a84e0da45d44373a722154a180c3bd11050a9650b90d715390a86641894712910a6e89891371a1d093e06a8c252831091e56a8265167508c686c92550615086e15882a10569082e180834683b74df430c41b18baa176c4d34169987a269a063c7b70395022e01581b10b41012686c9255060d011e7018df70306384200dc0db244d000600d8001009251041a28163008e4e2c025c04b077205ac0b88f8880973e747a181831fe1011e00d804921e64934118401b809200040a8804700361314aea80470002054400d84cb07761c8c614808b0092012c0b48353018d012e024808b008e006c2268359026e3c5200dc001009601249c5808b03b64934023801b263615f20edc04b000211fc045804700920544a1f8131096e0d4c0638c6082630544a8840c7aa021baa045c047000205440638723009249346118131264e24bc98d808a826304c4023800102a2031c3524169a7ee4da2098c001018e04c209bd0c90d9e18cc429413182a2582c8f940c78096011c0008049249a1644063931b271615f2063c04b2636000423f8047009249340a8943f2a2212dc06385912a021bac1a28163011624ba063c0dd01524bac0158029286a045417085910382082a045c3a12166061c766404b800211fc0238049249a4e2c02583eb287e481c3b0404b80920004023924d018e50fc025808b271649342be40c78092000423f8047249a08fc098854126ae02ec063413180924b9c000847f249a08fc063c81d0dca2872045c3c326ba086c269404b877e22aa023c047009248242df929f0d1a000492686c1069e1c2424084bd118d011e02492090d82000434685bf008e0dcc2aa81512a2212e4888404780024e2c02481510096022c0239326812f0b8c1b24047a41217142da86c10b7e1a341b98247253e4844895847f090211ec25c84010ca219c418080468117000402492090b7e1a343608709009248240258001271611fc25c840108a201fc3598049241216fc346800102a21b044ac83648097012490480010b7e1a343608709009248242e285b50d82000434685bf06e6091c926847f090211ec25c84010ca2114413c804b054a11b2025c4b900924a7c346808a800349e4000401b8786448a000c0010096037c00d8049249a031c0988097026e43c204bc049249a04c41ec80010096006c11f90eb02d20f940ed80df012d076e58281b310da2ef462786c7176d05a600d80c7009249340988591009643ac3af823f0a8213149c08aeb0dca2902098c0c70002012c06f801b00921b040ed90f10c1204c431f816883b7012492690eb120215049ae81da82d3093c2a04131a1e218fc92688e307ad03be0bd81771ccd012e063800100920a6c02590f102d2012c024860905360efc00080c7003604c4926929d01dd012e14d83bf00920004063801b0262493411f931b08aa45a402587330b220f94296875f12260ddc24481f3007e244c067856b19550a6e0248001018e006c926854126ba08ce94e8558826f04dc0b4c3e508922ea426241378a82192c650409782c6025ca3740ef8ff602a2063c04921e6000498d929f0e4a006e00d804906a64934a20823f0dd6170c2da929f287e00040aa84030a5a031c2c883e907760d4c37585c30b6a0fa41ba83d906b249bc374816306b619dca20929f253a2c9c077941703c2243c09b8ecb12563ada077c87702d2243a063c35906a61eb40aa8c61096e3c5200dc04901de0d44926927506ae49bc90e80c7046208fca1f8001253a058c1d088df07f6006c4dd40ef8002)) (q (ReplayFast.packedGroup 6 0x1de625e895d07ad1abe7c981831e7116ee2dd86af1fc51cde3658f95031e3c72390cc632ba109b603e826c8deb079c0f8903085470f4c0608e8682570a8c09546e78402070a095c12b196d1b8606981f1217d16ee35785ba8dbb3acc7de817f1ed91ac6358893d0d6213ac48c46b189da13bc4834297852e00b4a2a45a98d6205bc2d446b19f7a05e473946af8d622d7c797817d1e4d1aa635786a90ca11b2e0c181891e751afe7ce8e87030a3f9a358c16f02d63db2352c34122b919ce2bf885e8cc729fca3c89a48c97198c3258315159d198e5d68b8906262ac2325caf9061e30ca31ec1f52871182e26d89b48b773e640c08f3e8b730ce489345959432279c18789ae88970d0419d89ea888f112c2238512895b1bec4db834309591626341868513e515f633189a08a5f2a7c3d189b085cf14bc1738b028ad7278c54b831114290bfe038938885cf0b9c17f83110ad512a627684a9155a1694562456b8fae2c4a297c90911fa2dfa256c33d140512a6189831517091246189855888fb0c4c18a89d288af286423e8a9a85cf464c1a18b3284d717cc22b84dc837f0b9c135414f837e053a149cf0920e60a4c80b445588aa2a72244ca95142a1b744fe43d181460f4223ec6f5153d11e64fb84db141d11b672782531de9115652b8a1b0532280a1f9cf7f1f16156c7a843ef9e4639b40b98f9087cf399c1298f5087c70eec33943ad800a0eb41d28dca85cb19e432d94af05a648aa15bc93312c20de448642a389da1b2a135c2e500f108ee13f827d16f104ae2718ca4812b368c4b8407f80fe02542a4835529020e8439b409582560adc33786bf012a125c88782a304d6183a04ac12b056e08ec04a93810cde11a425486c90b2a16d42dd86a50936109211dc12b0d7e08ec248849707c60ade095807f0652009415b43e38cde31b4241826b8cde12a424b86bf064e0c749c08478847704ac11d809500fe0d2c9c093db0c9508ee095809500fe0d64012826b0ce908c60298c64825703cc03f823b28ee12ac25684a908e60d2c1ac835507b208c4029896f181a234c9619419244e0f8c095885287c70e8465c423180fe0d2c1ac82310932228a15bc9350202133a11dc0f300fe43ac11d426b84d63fb429890ae84d714bc29a8ff0847701fc1a58359012a08c424c849704d61b9c44585c30b6a08ec1f7426b8a4e08c603f834b06b21f8204ac09500fe08c41a5835904d616e4451426b80fe0d2c1ac94990fc1025603f83bf26b2052c04a93810c79025603f814b00aa229424f849d26f602541df8499119e3174a3b84ab04d508c603f8359069608c402585b9111508c603f83bf26b212640a5849d0462520c41b84ce846301fc0a58055114a127c24e937b012a08c4095c49f1772120415184ab025508c603f814b00aa22940ff83bf11a6127424c834b06aa233c9ac80e7056e0cb41f1891704610f8e361849d0932127c1f18917267651da1f1c3cf07e216f448b830a856f0adc1429114867f061c73f42ff86660cfc3d542a5a33e094412a8e98846708cc1528181030a399a152ce7503163cca119ceb71ee205fc7e0419b948a290450384db13dd02166ba816b1ac101fe03f8549010a564c2c884ab000a0dd445d8c3b1891021603f800506ea0efc1f480851556004ca464089800a0dd49aa801308a1021661d80050a9236bc6c2873703e6001c67995130a62066c27684ef1bae202c24a8dcc80ff01fc1f4808524e64b02042c07f04660fa403f8089010a55b425682a505fe127c4b188ab10764c6c3728a392c02290a17fc089009503be0778912854b01fc1f480852ada12b4152849f115611f407942a580fe02240258233a4d24cfc1b1408987d201fc24a883b0dc2149a042c07f07d2211203fc07f15560fa4042807f091221ec4b184a908e612149e6935512fa0fd496183d907c621cc94e83a123c50216044856b011201fc24484690952038404286e329e60bfc93492b502c5022603f848909520fa411980e126aa25f41f383cf2586104c044812b8742377203fc3e900fe258c24c849f091212b4095834d24025494374839501ae109c3728a450a0a28e2095c3e900fe258c24c848908e604ac62b8b0f072a14c453e883102fa03d40b186b105fa162484a412b87d201fc24c812b08aa3174961826b8f6e0e84859412b80fe0fa424484ad22da12644b18837093e12b43828ca3278203cc31d83f30ad20e8203fc48900fe0d341ab82a52a4a035c2be88af195a02fc0958395031a063c75b412b995a11cc2428497092a31b459386f11a1a4cd438a8721025611b413581f10ef115f6656892f02fe060475b42a580fe1224256920080ff0a9403f856b918e315a03fc2a5178e2c3c24a849718ae12242398b27195a04ec03f88af18da1bc494c93350e2e1ca40cf8535216207cc56f40ef81de56ea152c2a50ad649a400d87e08ad7012c152c48908d20fa427a8497092a16e42be88af18da21b40ac830d0e5e2d1c451860b07420bf42d7856b054a272a436c31d270219bca8e93e3090516e620a84548afb15f424b848907d221b423f8c6d0b7203ca436c49508e603cc1ec8cb907424b0c2d785268afb125c244846909520c749c0866f0d4a15f2244c3e924ca1224436952510f61224119886d89120fa445f849902960e5426783bb10da457c62b486d87d6) (ReplayFast.packedGroup 6 0x1b2e002956a8d6300148a54093800a024a205c00508151abe00293368833001420c46a7800a4442343c005138d199600293708ca30014972464d800a442a322c005268118fe00286a68c6f001499d462f800a200a2f2c0052265178e002910e8ba300142e845c9800a19422e3c50f1f9516b64db89bf0b5a26d21c6c38d14a516fe19e82d3106916de0e884168b53175c2f18a2a8ac332a4538455d93da136c5164555866a24ea2a6c6790d0a27fa2a5c997025226822a4cce90a16334a29ec319110d144e1a091f6893707442b0403f8c5e00fa23ec27f05b911e623e899906222652226ca0b0622276a223c4c911450cfe33d833e8813001436188850e9109ee13d87bc87b70eb4533850b14e90eb6288851714b10e364f884db14110cfe2f8855c857343ac63342b78d5e05c40bb8f2481c316ec070873716be3c9a157cbdd17360b4c64c41918cf258ca0bec17d0e6d06161578185031205f40c88e68830b0abc2d48f99030a3a0a157c2af056e0cfc7ca42b782e205ec73742af8b523f8a151c6010eca454c38f426b8e26286a124c5f30bfe28fa0b7c32f02dd08a6224849a837714241354145ab86051207dc53d125503a616880fa81c305c436540d581320a8a04fc27f2c05025627f9284811307ec3a24043890a1b62020c67f113100fe3439124802717943324005802600149fd403788f229f2009c00527e5001e1ed9412800b00140aa890d12b214fc1df80e5098e53ac446400580265204009863f0c6e055c3598205000e36ac01b80e727460104476800506ea15245c68094806f0b8c01f86b3006e36146ed8dd30a6a259201bc1570c7e18dc00986b30112001c97b84bd1b56010c01b403f800e18dc0ab80130c7e12c425c84c104624e2c99380e8806f09240dd4007811216dc31b8157002600141ba863f0b8e19342a6800705724be444683f1071a010401b9289129100de1578012800f02242db8013040a055c00283750b8e363c003923311760efc04f93e6800f004c6c780890d66001ca8181ba800f22340098d8f011216dc31b86d1040a055c002863f0492037c00383bf0082006401b803f0d620ada01fc53901dd001e00982050112363c12480df0d664e8c6ca8d85000e03540704007800e055c4768d79000a00fc29684c1081200dc22341bb800a36f46ed8d150452365a070cddb1ba6027c5c781ba813f36f46a482951b2d004e044836505c6055c04f800506ea22ec00980e1011216dc31f85c90c8a33d41218c53011216dc04f800506ea22ec00980e1077e1d8c44683ad0aaa144a1d6c6b3274636642a4854b0a5a12c4b068d79075a36144ab8d48837700141ba854917622ed45be8d891619027e0dd80890b6e18dc04f41bb837618fc31b844d0d6a001401f85490a9614b4258960d075a35e49d18d991b0a001c655813b2716357a0ddc88d0c6e16dc04481ba889b207c044c0890c7e18dc8c38549230a0222223c13f027634ca157c4c1055d0e364a38004855f223400285492306376c4a78d48811325641df85bf121a18fc2db863722560abc35a808911ba223407993210046111a157c959077e16fc486863f0d6624840a884c712a60f6492887790a92152cb068d4d055e11340a883bf01120fd46e68d85000a0e9401f8007071a050c6dd49218b6e44ac2df892092b300141ba88bb12a731dc2dfc9590b7e14e490485b7225612e42a4854b121a58344a94959800a0dd445d84b91935255e002803f000e04fc65549538a923c546bb80b508920a848e083ec929f11dc9ee4949800a560c525494790c2213c1bc8840889b251c98a81eb1b19035606a844c928f4c546d249458046017c08b42259c76406411290608faf04f40a18f428deb06743eb46bf805204d21b1c6f512a505e6129903a82df1afc0bc816f1ce902b697580ad2a06575c1b149439db205cc727494181c609da49fd14d0a4924f60e3824087df0fbc49e8e7b02fe3cda49ec16d02d6395a03ac07500ee0bb2499d2652a4924ae20984f6925301fc0004921911a51da48cc24117fe02da045c08b03ad244e33c93b90d41243625883e881f703ec5524907807600fc78742bd857a2f347b282c120790f4e1e982a31c250afe58d84df1631095e15290612062095c75142bd979a0afc15e8f4c8f03125c5f5438f86ce0e943c0838e920b11fca0d449b87d6540412795088927126c24940a78056029a2c6c58d29f1240625a84b300f116362c68c5a91fb10ec55b48e9928a3bac1478efc811706ac04548dfa58e237a471c57b0afe2daa46fc2190bd62bec59f85d091bb055c26348d787665232463cb9d170e0a645bc48bf8cb62412455c6b90c02083485d43738baa0dca135c46304d5214e2bd88528c531a2c68b42a7841a18a4153458f8afe2f521c9c60707261634aad41d58d1e163c0ea942086d70dac4ab488b8caa1a7243dc32511a6025a439c6792aed21b626080970986234a17cc65b04fa0be2035c27b00d5214ead494ef0b3d044e92788d71109041e08981068c2753bc30948458c0e53e217cc2f909b920ee2bf92be82cb17640b242f98d7a0be241bcc2b183d1b168e286c50bca269a3f5c68b04fe1faa418c6c318a1202ea8b89a68faf190c9b945b9a18616e23d5d03f23ea405212ac25504ae40b23d1c5c10b9610aa088c11120c10dc6b0690cd06e1))) (q (q (ReplayFast.packedGroup 6 0xb3c2af9127027a15cc0fa82df0d6a0f5c3ad819d0e2e0464aa6816b166d1e8665388668edb01541a9834b00a610a23b5c76b11fe0c541888ac68ed730bc579830f17491d66076847702191c461af8365065e46fa37bc66502691aee202878d256d180e34181b70b1d16ce059833d0f4d165e32a86792ae913861a0911f253510ce1a2897323510c862bf867906420a04197885f0acd02f6282833b0622344c2d28805102a4312048d25d012202f211dc6910cd611a42e440ab804a02ac2c9885b109608ec5298a47143e2934524871114a108ee42d823b0fbd0db627289f48477216c012823b065728b4153c4e514e108ee11d885b175d08ee32c82d30b2645cc19785c70c02244a055c23b046a02ac504423b804a0594177823b091109ee4ff836d150d08ee012816505de11541c6823b0aba13942b0426189b6274211dc02502ca0bbc22a913b24060c3432993a10be6207c1c6845f0d8a0cec5ab876d102a08ecab2416584c20594012827b152a27f453082990d7629bc3af87a1111d09ee0b2800084c3059413086930b8e45bc19786050fe208d450a89eb14164b244cc85db04ca0834506874d0f3e223a0b2c2610b8e45bc197924d0fe2317428e827b02ca08d450a8a07141e4b2421d899924fa48b4968416584c2493428e8c5d02ca1bdc51f416584f60984926851d0b8e05740b289fd14f61efc3b584e082cb09ec0ae82610d26171c926851d09ea1814012843313ee19d43df93810ed20594512427b84c2493428e8c5d0b8e45bc19784f50fe200945068a7114de28dc4fa8a69042602cc14c843b0c060a9c2b985d9234a165c3ff426184c229b41958261151a09ec012843314f2129c3a3432b84c209ec0128a5f13f61d1c3379381259228a453689a90792118c285815d22fa1d7a130c26113fa09ec2d982610a8e176c0008c5d0b8e0cac4f746f7947210cc51b45b384c219b44cb432b8aa227d2130c5c70b6609ec13f80250662098454a89ad25920cac32989e507422a1c8e691770f6a1f0414791fa84c30cc40e882130bfa09fc14c86bb2b66553c2bd87c926321be40bf82608d77294486989aa8b671a242a3827b0d7a009410785c70bfa074419886f70d76179c408873b0eb216cc1e48a6e8eb30cc413f86f90eb245e413082cf02fe1efa408c331041e2a54132883d150d1bde01293812742204454a89e504ca0c3c37b4811853229444ec830f23311aee0e88a2b145a553c8979550854f29249c08a2284f71fc450989eb004a285c13d8a090cb2285411a92c91332176c2bd85f12406283450286bb08c20f242e381d1054d09ee3f889eb0fe208d49648999142a009450b857b273a571c18689d314220b4c13d47df93ea13944f64747951e27ec14c8a4e89c3009454a8a2b270217ac528443389c24e04177852d02c6000462e843308a205747e344e18b8e19b427082ef02c605746b8874709a21f5662e80008e8f137c2a885db133d138601284e1145a4e043a347cd8a8a15fc3e6479185a6280a3a3c4df14a5171e4db85ad139e171c305c9c1067e4f5a2e3c9cd004a182a2d6c33f138616b462e89bb0dbe26dc4e4843b0b8e272c41889c102c605742718fc7139a4e0422845c7867e270c01289b28b5b26dc4da827f067e270c35e93a9137e13fc09492791aba1f544e0433f9382171c4df850b136e05742318747275216b44da89bd09d21a2cad289b909ba0cfc1e589ba8b8f26dc4e0815d0dbe058c3c889cf0d2a47e428e85c713751e464db84b10c17182c4e5477da3ea23e2312caef00022bd217cc4b9094e0be40008a6f14c22a5454284630a8a195c12f8a1513fa142c94342f9894e12e4362866f21920c3417c8625152a17cc12f8a170eda29c2312c2f90cde432418684a704be0f6c312871f8e3e29ba312d63714d6189450842f9894e12e4362866f21920c349c08a9d1462164c19389e91436299c1ed8a7508c60f24a3182f88e3f2a643128a148d8b0644533867d1539170686391a71075108e22483cf084610ac89491070b82171438f95008ba7174ca688b710afe2dca320c3131399174e5b788e316d90cfe19f938113990cfe19f89cf067e2704177859582ba0cec0b183471f810cfe4e08449079e18249da851f0c82109494e838923d62f941f585d306ea264c1078313067e2a5432a881116410cfe1078313067e2dbc0ae87910fbe15d4197877d16e50cfe32a86c5101a20148d687c521ba416419f8b6b2a8242da23cc4790b291bd6a4c83648b771bd402545498b76152244cd55314a111f66168cc31912338c23e8b608b77144428b8cc282fb112c13540e18b7605f4070488d97f233ac14c8c2e910b4e2c15a45d18a16143c63c42cb8cfe0b2a048c0910ba115762ae8a04906b17642f389aa8bd70a644fe4323864653242f5821925e24e6c453806f03fe4c7a268c9ef09a2281a418c9bd136e0a644da481f94c627cc52382991415200e09483f28f032f6c64a81d116911de6aeb84a48deb489c07744a5894a0d92002c0050de9124e00284928ec700143c04749800a1d223a2c0051061044e00281128d530014354414f800a053a39bc0052a0d19c600286708e3f00145c04713800a2ff2334c0050cd1128e00284a28b3b00142ce441b800a106a384c0052ba51b6600288a8835b00140d643fd800a0ff2368c0050e11) (ReplayFast.packedGroup 6 0x3224312831308e9056e9da90f3149632fc27a865f2b724a1c2a28cd48257317413184b1096612d464288d315da11d2058c0250d1a1b0429680b102b6073c276812b11862e740ce81f90d6a0f5c00084b3096a0a2c62e88cf181a081e29a81ae839f009467380010bee084c012868d04c63174645847501664a2c281843b0e861be43c787e5080a168c30b85730d6a067425984b511a61daa0adc52d004a0ee2058c52d004a098c1dc827f04264ab43b48741251609fc956876709f6138c26f8c7f18ba327c34581292612122a020c16500820cbc1a9834506960d3c00f8095016216b41318c5d02b61a5413f8213255a1da43b38741233a4a2c0e7820703a20fcc64b420784fe098c0ad92ad0ece467410987690e824a2c0e78c990cfe0574167825902e6058c7c641cf993219fc0e681f9055e0b220adc27f16c6322c1098137a516056c39e40b18082007c04a827f0162182409b820716c63314aef81cf0d1654843df8767233a226c12e8ce50712493427a848c84bb09fc5df889b039a33943498570840f04dc020801f012a0cbc103800119a1081e0ae827f0a16118c95d879b111d073e04a81370082007c13f832f0f36056e8609521224d04de058834b026e4e7426241378a3e04da058c165068a058c1a98041012a007c1a58263065e54840ad85ad04fe084c058912682b7051415c40b18ed21d9c3a0919d2516320464c8b9b02520b2a020c04114de0cbc1a9834b069e007c04a804101621f5418889c10426098c8758a6f039e07e453885d7146e159414c85f7042602cc9458ea91d0e3a6439e86f905aa0b0486087e51cce1efca99861901ea056c2c3843d260e393a0e7c5f70bae23245d18b95118a02cc9458ea91d0e1be40a182d50fca54cc30c8535173d02c61a5834506a6073c62e90eb1fc23abc0b680b0839f0d2c1a98fe102be52647dc816b1ed2036435f80b682bf3f84a698fb9099210a2020c4e3008216b2058c1631f71010600f815d012a09fc131832f0426449c3b487670e821f2c3dd928b02be175c2fb825d2ab244b430a8619016207340e781d10ae60ebca95886300821f543c040418caa0104274879682bf0cbc00f821304c6025413f815d224e1da43a0928b152a19fc32a84e902be323c62e8ccb0a1621720afc32f003e084c131809504fe057489387690e824a2c51f8095069e0d2c1a993b70a3e43b41ce920f03a231ba04ac0950e9627dc04a89fd02be007c1a986c104c60cbc3ea90eb00021a5428e84af094e49348918207033a03bc1ebc6652229081e2eb820701de4d24651857b163e52d45bd420796462fdc5ed843717cd057e04a801f0232057c4fe816704c62fc458e820706262af413a827312020002103c7b10faa2f620afc15f000227f20afc095003e04641a583530956317487589fd02be12d425988d3040e0c4c55d84e71571081e7578fe102da3ee20afcc5d21d614b404a801f02320d2c1a984b509664d2446988cf085206bc18988fc812b0594500401f868a27ac1a5834506a60cbc0af8025003e0254080820707ae4ed487584b102ce04cc6138b2f15962e2c60b8129062a2f0a1ebc93507ae43ac467847d000212ac24d8aa1159251b4561449b88fa20dc24d8315108612a4583873d25a1126e8438fe10a66422431c842888fb2cbc5658b8b2ade305a1ebcc5d000230c42718c2c840f057c012834518721f540af8025068a025461c8b3302ce30cc49a90eb119e51b460c41678962000204ac01f02be04641a7834504ea09cc468827304ea24043468001004a30e46188c2717161adc0b3868b07ae02520b3c68b004a30e435b83c311a612fc04acc21186a025422f87e90f35007e0af80250d1a04641a7834b068a0d4c0ce86b5078615cc103801f04ea21ec48088d1097e054400082b1187230c46138c21036a025461a8be10f3d007e0af8101068a007c34686c102ce12ac35343f3a49a18144924167800228520afc55f069e0d2c1a2835304c6057c8768a1302ce1a241ce81d116622cbc2bd85d70be218543ee87bb11150e767e9904902e205ec7d286f51d31059e1a2815f142643b41a9834f02ce24d489183f318ba43ac31c82b90e5e2fa420b951d0ab60b041ce8f7e87e70d140af8167126a2f1428e851f000211f45094167868a057c50981670a3a147c000847c82cf0d4c1a2834f0abe057c876816704ea284c24d84a1293243ac05b841f005204d42c8828b07e604a40b58b2903a23e92250ca130c72105c14581af03a214d4596449b942631748758639082e074459684e31655059e13a947f295a18e4509853902cd11f65978c17184e126c23e4167a1f22fa420b872f0ab6059a0afc353068a0d2c1a7924d0c0a1a4c0af85b70b5e54acae8802f09424d7c63345b7a47a527a0fcc1f90ef9157e0b283451431057e87580d9016e107c015923682330d141a9805500a6015c65381191426227c2db88d882330d3c1a5834506a60cbc3b68833194e098c08c85ad0426057c4c38a95107a25e20afc0632246084c02b815f130625d40e8857711423f440b695b082bf008c01080530742057c651411984fe329c02b8053004a04644c588bd0d1207442fe82130e221cfc39e919d21820b3c89395b502fe39da08cc5ad06221a3434d827f00a6084c3d0868928b207442fe87110e7e1cf48ce87c32182)) (q (ReplayFast.packedGroup 6 0x40441368ff480b324fc293402380be01740298055004620cc1658023059e0b540b38055068e01648b0885080b3059c441868510de17cc16a82cf065e1b6c40b87bb096221dc2538655117e1a844a2882f05a214f2011c2cf1066182c1908167110621bc2f982d5065e1b6c40c87c500b2014c011884710ae13a4420844912d62184a5988668047182c02980228643059c441886f065e0c8443b89c510c10c860b3885909da213c255852485ab059c441851110ad0b3e029805523b208ca165c1a501dd059e437882702ce21dc65388670af60184031859900ae20cc0e8904a82cf329c433805d00ae018c0b388591066182c0e882cb1072404c304884708b210ec82342cb994e219c305883303a2059c02f805d00ae0cc44499043105e007c0d28929012d008e059802285931aa437641fd8cf24f242b34019858e4b0c00c914d03fa4b0200cc607258645340fe82c92bba052c35682cb0032183409242cb884a172c36542c9a58611a4164890d29450b2625a953f25850b1e961914d03fa12c496042b989da19d2157c65715110aae0ce88e10b910a962f6864c84bb268c4fa885314d908c64fa84e913d907be28c85ff01661aea0e7c7691032189a0ddc18903063d920d4c4ff22c105d67ee8fb302e241ea09fc3b326a904be7f3812f1f810266047841a806f00940b28a81006e009433a9381144a19bc96489a50bce05945408a7d063a27dc53d8a7701320c844ef41279ece05ac7ef412587ae127c93c412189560002084c31905022e4206ac3c90375026601294b914f9020e0a3808181ea04b414282b48047020475480231d5e0d5c0848e868047017c0118083022a20bc0908e4e8107017c031806100ba02649d8822101023aa402b8e9900aa399c011828d10660b1475b834f06a2000c74380cf0276020c727810b0e3a319c3b9898d2a8d020e146805f00c6018402e8099276208840408ea900b23b0c02b8e99128a0aac04181a91d1d026604c8e8700be008c06a81151c9e20bc0848eaf02430a547888e8e8213020475480551cce0d240ba8eb681ab02640408ea900aa03541a488a281ab020475482e3051a015473380991d0e04ec6f480d500ae3a64757883310ee0b141638eb7069e000c0f28227104609040da82ab10c2393c412932d234502660408ea900ae0d6c1a88003054a209a041c3a508fe3afa040c05700aa02544194011929629d42878a44800702047ec80830022000c5aa800d81ae5492001c0811fb2020c7ac800320d60634006400381023f64001800da4623a8a001c09908e6003483380811fb200440018efb02620e147169069074e517c385877b0bf2073a001c0811fb2020c7ac818b0f9e415409e9061069a02642398003001a419c008810d0e362aac386803b01023f640418f59027a38b403e80c128ba21aca1782af07b208843cc90650a8641b204cc0811fb2004400ad477004a24ca001c00d20ce02047ec80831eb2004409080ed024a049c77d94eb070a02fc06b90691d460fe41d3818b00061f3c1b1905523ea1fe2006c0811fb2020c7ac80110132003400a80ed1df604c4a758385287a38b4834847308fe0f74832409981023f640088099155638b204cc0811fb2020c7ac87831d46062c830801101320d340848efb29d60e14a1e939d08fe132a084c10903de02047ec80831eb204e4008810d02be1c6c834870d01ca0ecc206845328b903c620a858081074ba424c814701fa3eb4008906b030e03c47514011810604fc7ac801126923eb2008c13f1eb2097424e9067090a14ec835853f20d214b40c38ea3002208c2157c1f50e01097609f92e91eb103f607e9266827f04fc0414259805a0dbc5fd41ef98ea11cc98e413f827e3eb429d8ac0839f4cbc832413fa46214ec09f906a82bf4c8ca2f413f831a3a8a05cc3e528a10276338952c81073f64040c19902be2cf45a382591eb205dc835920d20d2073c04680b9009a04fc6d88dad15be32ac12e819f03de38b4394872d07be465c3c29409013a110c22285db01060204a9985f5272507be0f781e9200a47d4818425d82be066494e8b4684b300e4118d29d1c59073e1d383ab20ce41940d9c41f092a490a0afc63902bd02e605f80d101721054834415f829641ac0b8916d1f5904fe09d813f1eb203d477d415b8a76069209bc69f1cc504ae2fb857b0c2656a208cc1a3034201e2058cb4b067a2f7a04ace990582399a00fc095003e04641a583530da60cbc020868d004a02c425c84ab0cd612fc25e81330462234c000812b21e613d409b815b0c4a138c57b415b8626057a09bc27f15fa33445ba8ce70ebe1a2c09484630c3d04ae01282630a46493490481b30f2617bc0958641062604da095cae102562a9a09bc12b0f7e325c3b481d117ad04ae10995270f7d02c60208025003e025413f8119069e0d2c1a2835304c60cbc058812b0b5a084c95687690ece1d04945813728624ed425884e718f21744345812908c6122a09bc79d026e292c6488c5d21e6333427a8b82826f4ed4258888f190104ae1978353068a0d2c1a78119003e025402080b102562d6c258800116c104ae00f8213065e0d4c1a2834b069e046404a80410162009413f8263025633649da8137191504ae1978353068a0d2c1a78119003e025402080b10da6098c095800102b6335c26184c111a6) (q (ReplayFast.packedGroup 6 0xc0618084b9054e0c9a18ec2a7063a0c9e1ec80f2863b0c0416ec041000100fe16e81290a2a0e2c01f404188e60102180c2a707b23c52153c165039f0c0401281cf054e4e7452941cf86020e741cc95c7273a43243368199046a0c742a781ce863b1af41e385f50bb254e43e6820f133d0c061868025073a0f1c2fa839902ca0c7419483270766073c4cc89d3060228420e7c3c70bea17641dc85f50a320cec9bc85a71016073a1dcc6bd136227a4545820f0a8a54bc41d43b3942e26b44f28a9d150e1af410788eb0ed2566a1ced59d14860e7434d83b3033656740cc8a42876756740b28a42873332c421a8a4307320e760128a40873310d452183990da61a6c0cc819a873310d40b28a44870f00dc53f43839c0237a40b98e1286e71ad410184c30232017c1b2432b94fa0c8e2718a708323298405a800114cd02d653080b513b6282c2e38339064629940c8830d004a44ec9ce8a631442291ca828a5c8323160c0128190864702d42e38a0b0bae113427e40b58b8e282c19180b50afa2992055c25f01550c0632d857f036e0dca151ca5914b6138c5324109866e0f2c287815d0aa218ac30e86230c5a4c4205ac6d3064a02d453186c513e62ecc14085c70aaa297415185d50ce502d652e89f3004a29941718325033a197405a86c30212221c2e381b50f6a0cfc52f8a5b0d1e0c0425c8650816b009405a832314ca0cac25c8a5a867f0cfc0128a6303322eca1b7c33b00250cfe532832b89c62962191cbb3004a298a179c4e914e90b5e16b82c383320b0a16bc64714ad0b0e52b8647004a1152123c57f15b9073627a8423054106662c9825f0586066452481cd048e009452942478a2258da0e6c25f149a066618e8025227606640e68cdf09ca31aa0e6c199063a009489d832304be0b0c53884e508c20c7489d802515b22d0c1328593004a0c7489d851115b215140d88b43068608343958c45063a44ec2c98025039a1a145e941cd841a164c1a1831d2276009495c88131032205c0e687c5048e31c4a598bd2848f0c7489d85930d7200948a68c5517a618a442589e48333164c161824703321444b0a424783320c7489d95ea8333164c161831d22760c8c2f98b510332159c1238bf316ba2064132820d10a613845d5874104b63374643890b19810b0e18e913b04be294453784e5145506662c98b5103310a66288850519ad091e0128af1134e2bbc0ccc567103246b49c182630baa195c2bf8553036a451418e913b04be2924aa48246832b0dd43aa412b89f63f2a03cc0a300f1043e2dc82f28033181cb0f4011808204ac08780110c8e14748ab40118332043c0ca86790082196409586c3094e29bc00c80110d421a74168857b14da1a5c368853d13ba22fc4fa401194de1b4c3fa90b50022568a00cca730bae19e402086590a360064536857b03fa1a743f387fd0f96542c128833e8333043c0ca8679008219640cc8a970532146c00c8a910af607f434e87e70fee1d441618a00853301040ca86790cb2043c09586c3094e290cb0c88170f761a8434e82d10af62a4434b86d10a7a279c45f8a008333139c02041958962043c54d804109ce29c2087c12b0082129c25784b10b26216c425810f22e60cbc0ca829906550656336812b094e212c8b9831d0d9e53240e485930962153419f85b5219218cc42d890329c605640b284af058e48dc008849505ae06641a981951262267216bc721252e527c99f836485330a641d081fc825704ac9df84a70962115424485f30a9a0b1c0cd82d72b8e19b42ac836f070658dc2c7850d036e231a1c1c9f91422153cade436f942e27fc59295bc85af12c409593bf0082115c273961714e104ae02084b102562a5450b82d714e211841b784e715350dbe35e8a8f0a8e05949d09203153a19b44f286530d022a1c1d089ad04fa1f4216bc4b102560cac020412b808204ac2f58a14853328ac54683870b222a142bb949a8257010425384b102560b5c3a3804102560b5c14c86590a8e19ec2bd83830d3a1fdc1b78a0102ca4e8453a891d13d10e0e33d804102560b5c14c83830732567c500816515150e66517816514610e0e2bd80410cb20dbe19d81fc85af08d450c8a130cf6480c502959f142104ae02095cf00820a6463e4041894e12c4296884d1092294c1b78a570a3a1a54528816523f2011452a89f10b5a28cc374924d1412010435b86550bae084c0598a4f00065434585812b0fde09a413382d709e610e43ba805a86df0dbc25884a714a629344e28a5086df129c1a089f080330e6400c40db8b8a16f406d862e85e71804b1842ab84fe0bca010c02105550466010811886c7008444b432180421632089c02102250c06010886c85ab00841e841bf804206fa167c0210cd10b2e01088a4849700844004223804218d210dc02111c1076e010941682cf008412540798042236a031c02111a90186010846e80bf0084469405d8042234202bc0211199015601088ca806b008401a4053804201e2022c3450dd1009e1fe82b4804717cc0ed4021804621fc0b2802500420c7418040218042008c43f802700a60154031939d2276213c430838310820de48ec8bbc8043008c43f82cf00be017402b8021004e014c0308063069a0d4c1a8939d2276213c4a28861070602a44208379043601149f38f111046028411181b71c2e) (ReplayFast.packedGroup 6 0x10a40b58fb92932000c05c8cab001a3f8402d8f6902d63ee4051908702ee422421483a7075642140d99082801b002402d8f690a764224ab9818324623ee2004c0092112016c7b4800d02ee3f82006c00d0012016cab94009802a0024843805b1ed2002c78380ed02720074060815524625444757815f1c6d030600e80150012421c02d8f6900163c1c076813900763f8421494992422000c20f810d210a1c6c3f180b983ca07ac3d5401d80b63da47dc801d1f720054004908700b63da40058f0701da04e4026817f03023abc840929d25ce0d4c1a88e37083e000c83880cd210a07c49a14015817211cc00a40b98012421c7f08535006d00760b58fe080130efc0048fb900b63da40c1817f059a4222004c0a30012420c05c8e37003a03441ec83bf01ca055402981e100b63da40058f07027200ec9188eaf2ae603040c5945d092a4204385908506a21c64a1c810b047a422a068c3bf29190026051801d00163c1c02d8f6901a238dc00483e10d8e421424a88e72ae5002600e80a301a20f641ba848500b63da40058f07027210043ac86c70e2a42143bf84952112201cab9800907f5034602d9543253a55ca004c3f50822002484240a39fc2016c7b4842902ee4834844401d803a028c26293572702116a051d0cb003b0074906805b2a8610a200ed08900b63da400e9085090e0a8a00ec00b003a3f842988192803b0efc0aa934f01ca061c029866b06ee26141b8840f03aa20ac190400b81a2002c843801d1f720e14051401d8016421c02d8f69030605fc84494ad1d5d002e068805b1ed2002c7dc80f101ae0072078c0d1029a056c844800b02763ee200ec17f1d5d002e06880a3001614eca75400b81a2028ca5584732a5a0a3400e805b1ed202fc07180dd000638dc1ef847f0a76420c20183ab0d360b8c838813d03e2002a051c0d12112016c7b4818d24623aba00ec0a32106050424a908506ce03c42408dbf0bc6125c253847300b63da43b18713053e4054838813d03da034402d8f69009a0e140989087003a38da0a0c0f1094e03440a0800d1d5d0506844805b2ae104ee02d81831ed103c66df86d101a252ac7dc805b1ed2125c07840a381a2016c7b480a51f72028c29d80f183064222051cdbf01a211fc1dd814d0145034609d80d11fc2016c0a08535210e0efc0788428828300dc09dc18908e6034402d8f691fc204ec29680cf028238dc23f85392106421c1d59363288905067f0805b1ed216c40a041899fc2016c7b48c3f028305ac7dc40a381461b42068c05b1ed23f840bb9088819f0344067908680b74d2402d8fe10c72062484440cf819e0324061814120ba38dc7578449045d06260b88fb8828303240618e3726363aba02dd2790022051c9008639211249e424e9085210e0fdc1d380fd00a2127c2428dbf222a03d401880ff1e0e00ec0c483530006034c175908300121e1c1a890710416050402d42eb8c6e53fa0c4d0891f720624840423d8406470a105d07103ce07c40f6903f20ba082c80a422fa5c236fc117823d08164c6a166c0f11d5d0a9e14282b2841707fc9e7419783fe015a0c3c3bf0a7e13e2052c47f2955028e2638691099d0196939915f028e515c93340558dba01540c381831cb50156737818d1e4d00de02a8a0f0b8e084c09f81930d2a1b04052838714f6175c01b80a3066e065c33189f7013e1da4105867514fa1a1cad98285050629e4302874d29c20e5c131806501e5082e0518055141e171c109813f014a065c4fb809f0ed21f1418681930d2a067417186b505d615cc1f991cd14f1065e05185c700aa283c17b9179101e0e1c8e28a76832729ec000813f8b8e0154507838714f62a0410985f30d6e27dc3ca9467103229a453b84d711d502964ef838714f6015401b8c0b0cc2201486e8a0f13ee49ec051c92d00ab0a9c02a84ab032d015693c80a31472296c28a89f70d1604a41538a690a460f2c02a8433150101566ab8055134a0e1c53d85d71156171a051c2a713ee00dca3b80a30956296c2ef852524f24582051c2a70c12404a02ac2f30326496c95a82890c9e190c18d92cd006e0a9c105805528ee17b4361821922064c4c05280a305aa04fc3919464841700dc0794193806e03cc15382f30d1e0e1c53d82cd1502064c4ef85c70be627dc342832f0eca20543798661061a086436186b70bda440c51c80b30a3229dc3f4845d032e19ac2e4828704164c4c2938a69253a135473942f3859a2a042e389f714f225a42fd4193859a54540ac8037054e27dc0c99476859b0d14153868d13ee0c6c80990d9259a49c42e386090c0a20ac51c92110b6629e2153c9f714fa19fc1c38a7b0bae0a9c4d2831b059a0a04931925b0b8e2a041978a770bee19cc3b242cd854e269418d838714fa195453d89f7006e277c16985c72a1a29e41668a810c0a0d1493092cd05120b3c07942cd94f629f44108a76854f171c4fb8a7d14f619d4132885314f20a9c19e811315024e0c53b41138d260d1408942a7870e29ec4ef873914ed08ee2b9953a832f00dca3b41939502171c8a9881b0e4e1554171869b051a519c507848f0d860c6411d8a5b0a2e04a40c9819701860a9c53c868f004d0a9e8a98817233a1a142fd81d10c420b320f7c399073a0f1c15381ef0b8d0a9e1cc82a7063a0c041798a9f153628041a093791511))))) (q (q (q (ReplayFast.packedGroup 6 0x63407c415b91ae10bc22840f98432009c321830900360d9412082bb2462000c0c780f9197a03a457d817902b62ea478a417981d205e20c7c00b1c6640ec08dc26d1d51044e78c8f8920f623c48244027804e044c00d82190482046c0c6d52d06c9046e08d936f0612018c0e3863b00e61022013c01b0d860a04013411384822bec00d888705760edc2c8818d022641f20c6c01b110e03a407c824105762bec1db8179808a044c48f84ad0b8e05a44ff8a9d0bf62a3a0b4c2d31402280ca5b89f882270e849f78a9480370864120829d06060c2491083510036044caeb85ba803703e41208afb167e086465e88fb053a0c0c18487b902d21a64319835124421b0c07792110036124c2124169a3ea0edc0ad869702ae4b04220856c82b71cd41d8856c82271b0c0ce86af22d603ba07ccafb068a55ec93040e3a1fa485c07c83048197034c0658e3e808326ac0208113002501060ad80e3136201044ce93b50a3e26b40bc89a68083010407189b107ea004c0d881690d2618149e58999031304242e3416982d217820bcc57f0f5d056e009815b0a1e26720adc0e31362004c2858c5d1341038e00985111356269c07196371359038e07181888243138c00940e381c6004a089c03701c7138c9c089ae8027038c539801302ca29d2071c1210b8e268c53780e314e2004c53a815b06260c545068045022609720adc265048e29aa090ca6f0bee171a009ca6f1346038c53885f3270229cc0098121075a056c02290c7101a46b441d8a6a824319542f986790bb61b543f98819113a29aa009ca730da6268c50687c70025038e53789a3024229d4071817913ea29bc2898a748243048453740e3946e038c0c4c4b9006d038e9c08a730cd6176c2808a6b196a06245368313062a1a3c506804501c651f20c4c02514e619742fa87f30d0a27d20bcca6b13460094539865d0be6206440a86f3218e4714022830d10aa0c4c2478b910ae615d4886884514d9056e12685c713ea29b42fd857714d501160a0804513b205640cb404593ba139c5d789e7002e274c02289e9290605e20a0c141006d05660ad80178b8e005c0cc89e713ba063427389d909d227540c489d7079601144f486b92c3220643c68159132a14dc4f0415984320c6ca648309051249f43b082cf08620e2416a9352802f06644f3818d05de05644f1804513d227740c489d70a1a0f2c2ff86b9105220b48b18819102a452437984dd079a278423391c511d614dc18b82150422005a0c4c18913a6063c0cc89e6831f050401b89e3008a27a42f989dd0bae063c27484e713aa27644f0819313b61a0c28495a10fe620640d08375184a265444e8196834301144f489e313ba064c4ed95a1103246b40a0803709ce27644f09059032f12e44f24193828200dc4ee84e713b213a44ea89e113c601144f4851b095608a44f283750a221d520c7c65d13c1063602284d313d105060c489d3033205020c4c2ef008a27a42ca89dc82f309844f2415f89c600da0adc0450e0e27a2022c0450002278a0a7c4630ea50116022803702ca0506af789e6808b31744eb86950a3a278c2e389dd02ca01144f389d30bae042209dca2f03de2a5a08bc45f01e1015e1968056821b05e4001410ba082417c1298eb281db13bc01b405181da23ba027c051009e4112078c6bd0fd50066019801881d31b0c46f40e3835a1d1206dc5cd01b50016324800481830d74003835e812b025475440b9897a12fc02940a393d628041898996813b27ac4e883111401020eaff8a9c80c32624849405581fa0302003c00701c65492024cc7d13e1001e29d80070092038c02e404986a6001c94f80250342015405c91f306b2038c1ad827303fe12c402b8049001612b404e88b913b6145c29740078342015405c91f306b20d6c1a98263000e09cc0ff80a300ae52ec0be809d0105001e0d080b900aa0d641ad83530232250433684af05960eec1da92e901e2001c966926121b20a248a38035010e0182003c1a100aa02e48f9835b06a605f484790751e1642447b8908d01d203b400340f1a2de49bc00090ed13fa15ac15e40a383320d4c1ac926f259a0154071835b00925284051800a81a30d0c19e8c02817302e4067c4b7023102e61ad84b903fe09cc1ac939d00aa038c1a980570172002c0518049a8e20122060c3050512499a05cc53b24dd027647489148107278c4f289e92706278202bc4790015015602b81a106b20d6c04e80b906a6306c29d835b06b2015c0d080e3010605f402a80b70052045c15a8b11018223b444a40c181a20f6c84940b986a614ec1ad835900ae068407186e90f5a1bac32193950b6a170c15a88f3022e09dc0188237089e3c5204ed327110e058a02bc53b06b60d6406080cf01ea4e740d08353096e015c23d84b900be065c47993950502123c374809d019a02e2068c5c70df60cf44f540cf8c1e0ad2060c1a1018212dc02f40c188fe0302066c45709224fc2060c35906b60ac458880c6817302e47b38fb7030241fa05cc1bb1f6a063c79240a38a5e028c05c8997132a26b41a095a681730c5448494da814726bc500834129b501861f18f1480b704b4099847101fe1b62010c21b00421a1c0a7806080770da412c401d81b6102a00ac151048900361e1895c801700240068fe1019e14b402d8f6900163c1c09c803b009a) (ReplayFast.packedGroup 6 0x8a401d8a7d06460682117c19d024908a600f8003043709942e341fd8006007c01d41eb83d6292201dc1fd22de119435585c7147e2a34530803b13f907f6232800083bf4884a7b921e823b0d1408e413d888e03a208ec13d023a07f400386ab24221a4ca7481df01f107f609e86ab023a484434a8446823b04f435586950c8604740dfc0e925d208ca0bfd07527323dc20a6c3612462095a09ec643027a0534090c12101e5053634a800102dd04f61a292b4823b4974908830a820f15ecad487c50ffa222a072c225006d02d650185f71436084c54e81650bba151435b827f066257143b38703224e135c53a40718caa07f201fc285020d00ee0e885fd007d00c627d8cf6802b0054038814d0062068c2664031802a00c425c847f01ca037410d4031802a068c86f4015829a53ac00a84b9098200c408e82db26d20dec0df8325054d00c6a75801509724da4018853f098255140d94015a9d614fc29d8015000e4e2c01d83eb103a000c0b88a21145a20fc32a867d0b5228ac0008057146202d483d85f3214642bc7208f890fe60eac113813d0dc100eea75938b002a14fc29d85b1007608bc98d86e5146a28dc2858fcb1f1205fc765403b876a00ec1cf839b0452093c3d191290c0e1cda117c24f084d08964bb816484370fac0794121806e0484097416982a20b2a0abc3c302ae014a093c2b7024e3eda012c02502d1085601293f0819b009406640a3804a028a04ec025013904ee012813a84230094157420b804a1d3a0fdc02508ad07c6012847883d7009444641e5804a14ba0f0c025177507560128578839f009432540f3804a03ca0e6c0250721072e0128b028383009455941bb804a54820dbc02519dd06ce0128f14835b009443c41a1804a2a6a0ccc02514e5065e01289ae83270094500418f804a29920c6c0251431061e0128a5482f300945484177804a290a0b8c025145d05be0128a9682cf009443e4165804a2a7a071c0251511011e023816502e2038a0b2cdfd02d638120adc2890069056601282e682a707cc2c54137805202da006c155001904be0129476823f021c17e801a808301044cd401d803a481a010c0330056008200cc68f0031042e8a6823b258502d65188517144102b600380268117022c08540ab8d1e15ba052c1570d662b8a041c1390e49009605680250bd2020c95781588107171c05680830cf20294186858301560092052d13b004b066401240418082267a012c083014a00942ae40ab833208d490140a5815a020c0528199046a136c337802506da0e32052c0ab03324b2404186d3039e0f640568249147e2a1450a80a5106a26ac1e384e514a24e7418680b510d102ae0cc80ab01061b4c0128488815702b404180ab006e1b4c2f9811f0afe578c9d387d9216a23d40cc87c6823f02b40418199023d02ae17c80aa816b083c13e85450cb619e435c8be3277a1f4c26c913c8157571c04186d3015a00940558675016a066424440b582b213ac526857f274e1f743dd94c113e102ae96486c9110216d4056815907b2020c055851b03320dac05a812f142226642bf8379036e42949d7901e825f136c4fc833b2a0902d60cc8083004a0e32055c0ad02b2020c05580b5025e2934301899e825f19e4acf811f9422136c4fc408382ca0b0c2c98165143602b408f8159025e009404190d31361020e545808304fa0c3c3c887bc825f059454c411f82ca164c01285ab08a9038e0bb8df4815b02b42f486cf015a066401293a113ca4e04186832902ca294c4d68a1714e22a743338461041e09ea056c0ad004a2a542d5825f0cde4b240b28a2d153a17cc53883c9076502b6056802514e102b60128a53004a139451640a5944607bc5374005800a2212045c2551d2a094474f4057895a0d5c00583510346001c02b92cd015a01140718f0b052a4064373820101160292056d2cd0502171c10f86cd04ad015e0a9800706ae068c1a8805705c204641718489096e12bc1e181870221022e94e85c70116095a02bc057015a4a742e3825703f6022a056c24111f6171c8fa891904ad015e0228057023e009489d939d040202b422a82250ab1047e0058057273a47cc0e580fd9e160a5480c40f984ae171a074c16f025d033e0038002814b4b3449e405d86fa120a013c01b01ba0864013805d06a24bd492d8aa9287501760aa801b01ba086402e94cb00ce16848a2943b0bda00b401483092c0e04543078f1480bb055400d80dd04321b0c02e83072a2a0c2494e91f5068a549431d86430e92004400b85c70016000c23683db052241ea02ec0c100364a74a288155068a544402e80110399017600d81552a2201740ec80fd072a27f4008916114c101761018166804f055400d80dd04321b0c01291a9004e0c2407e922728a250ec2d8951103b212c425c84c100ba451c10194ff054a3094150839513fa0fb408f81371c9604a423b8c9c804f006c06e8219004e0d4497a829d2875009e321863b004a009c25c84c106e6532c2f68f14804f2aac00dc01b004e0294120401b8036009ca6492731279006e00d8219197a03a421640a586ca5324995409780de24f2013c01b012e5454918801b28fa52ac10c8cbd01d22cfc57d84b902b60294265401b803603e44438241038208640138643061232f407483652956033c07940f98432009c32183090036)) (q (ReplayFast.packedGroup 6 0x22c2e34053872a27f454c86a514c1013e974853d008a07a4003821d07b607e40e4829312ce1b5c0c087a8808700841a6800700f2068ca37929d037d00860038079002a002429f853b03d214f49748021023201141ed800b00060ef40fb811280430e8c1e183bb008a171c00581e5004205bc2a494c31355008600186f1042e32b413382690f65002600483510076015a004d53700b6100c1ab800901620554958800300b60054010835105a21a6c17182e9013a014c47680b907460eec48380430156020c027929d043e032c0ac817f212a044478590ef211e04e42ad815281074ba400182d104ae020c0528cad23ce0b1415f8b1c8087014c93a91f503ae02241c99491259a14a40e08043039e1414849409d81ae050407c84ad23ea0272058c05b00020d448b7802102aa4ac405894c50c124b9c11f80a48163016c20140a5a5d249d44fe825716e2200c5ac408382fe424484a8f0b009a020a02dc0a505c606741ab8155256200841a8800900b60314058916f18ba49d49738256816322dc05840c584464a4c93a814c8163055495880031b86424484a8111024a034c1d781f313fa3dc402692b10006048ca8882711c75016e001819d00b602c46e19091212a044409280d3075e07cc4fe88b1116a3dc4091826e816306740be86c32526444c14085e3092648c4a4b86e5162e0d04058405b833a05548b78c5d00b64b9c2e990951f16062c76640a5aa4a0fa4aeb404388960702010c20902ae035c1e181550d66133c052824b06a248741ab82ed001645bc34b824d008603e40be80cd03ae370c01040b592461c3a057cb0f241a031204fc88706a24a4a04ec0fd001501e618d853b004d01ae88b936f068d01261208afb25a500fe3518b9e800b00140c84019800a24340c84013800a06440098a9d09620392009c5c7140619fc34d8018800b004c03580051532171c24286c5003302d4545401380d6001407284b9000a01ac16b4005800a0664048809f000b001404e80490972082c01b4005800a06cc62c809c800b024419a8683000a22648988817015e004c5358a490a8a045a009c335015e58743419131103217cc13f86bd09ce0bec26b8a4d05e223aa002c09d000a12e40af8a6e800b004c04e800504e609d405c40058122004c341809d066a246c0228485064a12e489885c704260b8c0b188190f8a00dc40b85f30bda1af425e84bf000a03542a2865d09c652cc47580f114da0f1422e803f00f200641be8b3926aa0fc203cc5ed24a601e401a40d5813a12e401b84e314d502be32e865f1499027604e80130122171c19c86830c021d9440a806b03f61694022832501aa0d1c084409d8122171c19c86830c021d9403581fb10321d04109848504c6001c97f8489015e175c30d809d068e12ea084c0c100ae0d8206ac03701220354271856081db08cc0d040d580d607ea009c10901da02440a280d502e2027c00940d5828a05bc04880ed0332057406a4145821204fc0a28091062601ac38f414581da02442f9836e827f11cc0cb804109d2268a084c13f02de03b42f98091032e083c084413f81da024409f899f14a217cc31889f0827f03b4341806b090a024432f84e714de268c2f985d706260f6c3f940ed80d608540b280ed238a2a2a076c06b042a26c440290dd1406024410780ed055504260c981bb0fd903b6035826a813f078c0c9406b80d605bc2e395f1006e024419b821313fa29bc0ae850b029e202412981fc813b0c3418881450089024604e80370086063425c83c08087010c04e8037031a28540488a168087010c0c88a0d013a00dc0c684e7094e2822021ca15013e286c2f98a170cf206342eb86552c22145c3f9830d0086011424786731421027e3ea8a14813b0ab40c640918122281c4f5867f013e286c04e82dd0ead027e50696190f4a2842048c69b013e066c04885d70311027e2eb85c705ba027408484d0813b0b74b0b8a48812327d4afd8a0c80d71214000404380d60c4402187db1409010e14681f100d60c4404e8a130086072c2f68091140e0f0450684e3027e129c224819121aa2844284819481230a340f8806b06220274509804303962834286837f1421010e04f8a050bda03b402193bf07fd010e50386050d8206444f580910b8e0b4c02140ed8d2647e41ff409f8d2607bc8fc80ec80d702740bc818d046a0cbc11d81cb0326171c03582130ece06ec04f423b8d36075211ac18d04fa1a6c0fd818d033200ec01b85c7046a512c0b1817703760cdc0598e6f0876481c7dd42358d7a063c33e84630e66038a04ec28d046a0a3432d94e70b8e074404e423585a60272119c1790af61a6c369819303f617ec36f4229a1d64c6c12041f99346065c27384e90081034653881a109c627fc53e81e901a2205c3ce8a7d111e004453140cf819e26b20f4c3450075033e10d80ce81a358bc54e40cf845203441108233061a07a4067800301822fbc06c95d71b861f84451819d094507a60678229068e08cc001834f046a0c3411480d10bb62a742e389ff034221c443a85f30a9a454c14d820d062a20644f287410f9607e4b13825b0c320a2c05780c303d20ebc6008be8846b0c3407a888713ca0c540d04233844208cc067823500060404074916d114508d6001810129320364a6b82a881a330740688b768467002c1a580028453) (ReplayFast.packedGroup 6 0x10ec93e85c680bb230c2e3405b844a09f405e81bb05e901662e38265032d014e97394d504520a7400b40318062171a028c2d303410136143815a807b04cc09a806d026d00c6018804d023a0d1401e81e9023a0d143748523009b00d408e834506c607a48b78045009a05e40c981a10af616fa026c15f13ea29b4538867b020d00f68fc958e807711ac02e40398caa084201ac03b05de00e401a8a51094e001201dc03b153228540b78a6f09c607a401b403b807629bc01c89fd0a224af440b879d14de129c4478a60807700d4528403994de057c0b74017802e0d9201ad55302dd00c61a2803a805f00c43f0401f8462064a00bc0c1001f003c00b801f06960d3c0179499111243ac0158029011e0d1c07a81350d86221c18494a10472026420c8916805f005c007834b003e0d3c003803500720d1c0178125269208b497740399b0e05b44578d74805f052c88a8081005d00d600b800f006a07fc1a5834f00d100be01794a0806b003c00b81ff04ea00d449b8ec2806b018400b91f51d32079c11b8de9000e0f4c1108e8702860d2c00580351c9e0a44996875b0aca155c16f83a9074a1a6c76687351d7d00d607a800f802e07fc030834b00160d3c003803d044209d411b8239006a16ec026817300b6167402c83d307061cbc8fa81f50fae105c04a805100a6003c761815111d9003e01c863d03a61c2c007405b9a6252640424059806a01340b98007007a09d42dd8017047201841a5800b069e16748fa8417012a079c028805900a50136003803d04ea16ec01a8017047208dc11080610fae07fc1a5800b1b0e384c2ce803907a63a1c03e809b0e161c6447b8ee5009a3fcc02cc3c300b50136026892702d23fb201ac0071e86005c01e82371c02032401c8d61047209d411080610fae0d2c005801f0b7616742b28e6700fa026c385870f0ee600d40d58f5103ce017a01ac34b001601840038017007a08e46b082750b76167463382371c0208847a180c91cce01f404d870b0e3201ac02c87d7232e1ca40cf852d003e019c01a870907aa149a035c0eb01ee462476c4067800e01843eb8f43002e00f411b8e010192088411c8d6104ea16ec2ce8e6700fa026c38787730e16159401c834b0016007c035805f8dfe0e8c02f834705de24e40a88ed880b3001c03087d71e86005c01e82371c02032411082391ac209d42dd859d1cce01f404d91970e52067c296870b18ce159401c801f0056024c03586ff0746017c293841d08262c9c292856300b2019a035c1f503ce3e2c2b18f50807b005c0418007007a3d0c0358e01019201843eb801700fe465c394819f00f2081a03fc03d00d6380400b807f000e399c073945f035d01fe0ff8276807b005c8fa8061007a079c00384170106005a01ec03d000e018400b910d00fe0b040b5841729323e9203fc061002e476c146803d03fe09dc00380bf01b2039c1038ae6807b01ac00380610fae005c1a7803d00fe020e06c940f244501fe003801700c201fc0f391f51fa501fe0038e1307a601fc7f6804d002e01841a5800b00a23b940418ff301120e9c1d58feb1fd20da4482408980721bf414693ae8107001c7f68e131d0e0f4c01c8061124e1c2c283945c80ff005c03cc1ff01ce09da035c01701be029c911403d929a0a2a00bc34b000e00f41a7806b05660ac414195d1002e03d4145401786960d3c03582b30502002c00b80a280d70184003803d1f9e0d2c005828f008900f6030834b001600f4147804506960d3c159828100f1019e25a9122807b005c080803d1d1e0364a4c80b71f4600a40b5812d1e9500f60b98f4b22da05b47d1401780c20d2c005834f000e0884139807905de019c0358565010602240a180c3007a01fc7798291002d01fe07a81731e9500f6005803d051e07b418b876f0eba1cc437f82df00fe06f497d83a30d3616140d3859b2ba2412a044c00b1d1e0a3c18b876f0e6201fc97d81a72ba23a62041c00b1f9e0a3c18b876f0e6201fc97d81a72ba23f4a035c079069e019c1778275044201841a5800b003e001ca4c80b7253a01ac014807b01060224147801681133f3c0648e1e8107020c7e78fa302d644547a54083851e0c5c3b787710e621c3497d809b1c4501fe14781ed037101e600f834680c30d3c00380790c723f7483d817502f6018203ccf631fba2fa40b594991f6501a607a80c680c35264754405b82a2017a029c9431dc9013e32e94fd270900ee027868d0076563a027c4ab007604ba018c8a3283e03a2004c00d002a05540d280d7240201fc0298009093a109c3728a3e8013014c0068009000e00541a6927302aa069406b804f00fe27f4018806080a700340038015069a49cc0aa81a501ae243403f8497092a00dc0b780f909de28ac5e582ff0ad20772027d16f03ba03e2018c299006233a2019c2910de208aa00ac015001a001c0048155000a14f40a08043240206948af927325e602fc06b80dd24f2013c1a685c70066075c49e81c301421e642a583e68067171c00286c30cd649e4239803300560a1c9b780690c7e172499e8955284e0774593800307ce3434236404f808600340aa81a501ae49cc003800512e610cc1ed94e903ae016a021c403001b0034010c01100090036008804300420d3400a800700f207a40d1853b0a7e002402783db25d2014c006923100b7))) (q (q (ReplayFast.packedGroup 6 0x3400080050062001c1ed800302120c3400a400d801a000400280310d860f6c256813d1fce424c01e8b3522d652b4a4c8103020a18fc08840158002001400581b10062171c067802700b1004e01589b0802300040028031001a49e429580168003243400885d70002002c00980150a2213a42e380cf068621ccac58819061a00843e594c304ca167c0228003001e088c1d040158002002c008801d0002002c01889b1153a0c6450185c7095a099439d80031526003c11140138002002c018801114e2268c53a84ad13ea171c10682650e7604842708a6d058e28da000c0910002004c2b08001002616540484001802a000400d84a708e631740f78011090a171c3fd85f709c627d451b867f087602cc0838a6b2a7a1ddc3ec838f0f12101a008c199005231740188177012200640084029805200b41f4402982ca00a40fd402d82ca12c40ea8029834203b433c800b032e00a42e3402b800a002c4cb813f13422eac4cf40218dde0102008c15d0022000200ec021006201144d8801d153900a665783431032042c3a092d102ed009e1328025ab1626c200fc21b03f100762e08a8a802300c400880050037129c01b40118062058c21d8fc70b8e481c48840018002004400d867509c619d426f8186803700c40f58a4900220ae200bc0ef2422012a00ac001034200c40b180090a3a0caa004c015001a002200ac705002a1b8c004801124f1005600a80110011005600a85410011005600a8021052e007c00b803d003a16d400491d70042006c0fc800f038a171c13280348037002c2f284b90365005e96c80e0802b0014a8a819d253a04940708047001e07e40e282270632049a004c029002a49e409784ab002e0c640308031001200dc3db8045003606141a48121041601440ba401b825e11cc004801501ea4a747e58ff11c823c6401288c0802f006c00b812e803749e400a4017a6de00c400a8027002e487c0a48c6301fe12ac11783090b8a018c1648035252e1edc0354017802e002600a80f524e6001c8af814700ca23940ed8029006200ac004936f0036070c096805501fe0d4418485c50b9e10ac1fd83bd008900ae18c809e80530054013822f0041009e6ec86c10f6d00961ec80f2802b012c0ec8035025e012c003806d002a549425582fe8003000401a401f8b8a173c92e80db0849002e029800b09ea0184007801b253a007c10c8017004a017c371402580ba007c03080172bae002c27a92210b75007e030800b09ea02b2005c06100a6003c014800b299200aa005c01f0052014c007806100ba009412094c902c2071c02d80f7265601cc8fa800f0015009600f802900a6003c030805d0432009403780730b4243fc8fa82010406002e252800f0b8e018402e8045004e561c005803300cd0096029801f0052003c030805d0432532401285ed038e090a012c0a928a21de200fc02900a6003c0188061004a017410c830926de18ec13c8289009a00ac0168039007602a4aeb801e8077018402e82190bda4ccc1214039836e12b4030804500de01cc05481150bda00ec16b80350a9a22b40348817258a33ec538846114a500b6030821906121b0c65e8049036500ae02e929d012e02da014c053001e0184012805d043200b4015802900720c24021929d197a24f403b80730702045430781b2808700e4014803128d2007c02b921f18cd007e03082190612017436186430c76011400f81b3039a0b4c25386f700860fba024c6430c76129c37b804318cd00e6014802b005a003c2e3806100ba011410c8087006a32f449e824100ee01cc0da8381022a007c0d981cd05a619fc5d48039104a0124a868a8280a70184012821921b24ad44a8808d00620424060800700f1009601885c7006a018410c84ad00a600dc361800b00ea030400b800f004e457c93980d100f6009409880dd112201c407d864480e3000c02e804504321b0c03885ed2206166401988b280e35144487843f0c2205c40388a30804b018400b80c1001e49cc03d800301a2457c0058219095a01740228241197a47d4a46859b004a479c08d8bc680f7017494e923126de24f203ac05d095a014c03a80d080f3077c4514075808a196c16885f700ea244c5014075808a196c16885f72a1a304c992891325862a4a029c03700ba011401885c7006a014caeb807508b202eca3689ef148a29044108a3a80a700c42e38061006e0174022801700a6457c27b946d01a227bc1728a4480db0e544978183195901ae1d0962c80bb0a0418f94c90d9a545410c9113001e0a34177822100d6221c00b805d01ee16c41c2923102c201ec00580030196171c18b87710e1a026c71182531bd101aea8a8219063e444c007828d05de08841a89221001601ac0b0807b023e023404380af070602d404d406b84320c7c889803501a254541688031065e067436180f70d5e219433b81b5104a2a2c01c85f3122501a653580e309ce2932033c10d1d510186192831b0041017e9a3921e80bb0c6c013801680b74fac1204021806a0084022809100b601740488163006e06ec095819880b713d40b180370122011413e800500b6002c0f883110376017c0f0810f0b8d017e360852102ee04ec2e3843b0bda02cc7e3801d1ce9016e27a803701220114002830d00b6148402e81bb02ee066402f878b21824854199819280bf) (ReplayFast.packedGroup 3 0x34224801f0d62181c18d949123ea005427382650016004c25c8a4e802b27d453680138bf607448f2400d8b8e001c007800304ca002c0068a2309e212e4524400d8b8e001c007800304ca002c25c84208017000400280310016004a003c001000a00340058007002a040449a8017018208144bf802e802f0034000800500160c6402285c70062005c0b289b10e722a2a00bc001000a00c41ed800d0016033c18c80450cb600541aa830d04c6001c0d886c50b8e17dc29686d50686008c2cb88171fce41d414d8167035a1eec16c803e802b003400080050016033c0d885c70062000c084826500b20c341ed8024800f)) (q (ReplayFast.packedGroup 2 0x5945338a75140604a42748a310d6232f493c949123ea4a741f3400b800200142e3803107b617dc2c486d5102e1e74005818f0332223c0c9400b8b8e17dc0008005000e1624008803107b61b5440c91ad001e000c00f800d079e1ac422485ed0c0e002c4fd804f13f1002e0008011000a001c2e3800f0006) (q (ReplayFast.packedGroup 1 0xc01b8001067e001401880070415002600080050062000c07240078a4a002426481a88007000400280310022171c003800f0006007c18d82190016) (ReplayFast.packedGroup 0 0x350012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29793 : (runProg 6 (evenMask 217) (s29793,get4 s29793 0) p29793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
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
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [39] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h87 h91 h96 h108 h109 h114 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29793 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,Z7509,(R u1 Z4 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1998,(R (R Z5504 u91 91) u120 120),Z1998,Z1998⟩,⟨(R u53 Z2821 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4046 u14 14) u78 78),(R (R Z7740 u64 64) u128 128),(R u1 Z181 1)⟩,⟨(R u121 Z1268 121),(R (R Z4888 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2178 108),Z5723,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u57 Z3010 57),Z6938,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4418,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,Z5191,Z1485,Z1485⟩,⟨Z2409,Z5966,Z2409,Z2409⟩,⟨Z3355,Z7126,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z717 15),(R Z4694 u120 120),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1761 u114 114),Z5328,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2678,Z6338,Z2678,Z2678⟩,⟨Z3644,Z7280,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3978 u14 14) u78 78),Z7550,(R u65 Z24 65)⟩,⟨Z1076,(R (R Z4840 u14 14) u78 78),Z1076,Z1076⟩,⟨Z2022,(R Z5547 u120 120),Z2022,Z2022⟩,⟨(R u57 Z2918 57),Z6816,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z258,(R Z4206 u87 87),(R (R Z7807 u64 64) u128 128),Z258⟩,⟨Z1319,(R Z5059 u87 87),Z1319,Z1319⟩,⟨Z2233,(R Z5761 u109 109),Z2233,Z2233⟩,⟨(R (R Z3075 u44 44) u64 64),Z6980,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u15 Z494 15),(R Z4532 u114 114),(R u15 Z494 15),(R u15 Z494 15)⟩,⟨Z1533,(R (R (R Z5218 u87 87) u91 91) u120 120),Z1533,Z1533⟩,⟨Z2444,Z6050,Z2444,Z2444⟩,⟨Z3422,Z7176,Z3422,Z3422⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4759 u14 14) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1816,Z5381,Z1816,Z1816⟩,⟨(R u53 Z2723 53),Z6442,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3722,Z7317,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4004 u14 14) u78 78),Z7602,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1123,(R (R Z4856 u14 14) u78 78),Z1123,Z1123⟩,⟨Z2046,Z5658,Z2046,Z2046⟩,⟨(R u121 Z2937 121),(R (R Z6882 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4272,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1349,Z5103,Z1349,Z1349⟩,⟨(R u108 Z2285 108),(R (R Z5790 u109 109) u114 114),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7020,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4590 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1572 15),(R (R Z5254 u87 87) u120 120),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6142,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3540,Z7200,Z3540,Z3540⟩⟩,⟨⟨Z901,(R (R (R (R Z4776 u14 14) u78 78) u87 87) u109 109),Z901,Z901⟩,⟨(R u68 Z1863 68),(R Z5424 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2743 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3786,(R (R Z7369 u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4028 u14 14) u78 78) u114 114),(R (R Z7659 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1155,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1155,Z1155⟩,⟨(R u57 Z2089 57),(R Z5689 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2953 57),Z6911,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4350 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1431 96),(R Z5144 u120 120),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u46 Z2350 46),(R (R Z5827 u109 109) u114 114),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3256,Z7071,Z3256,Z3256⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4652 u114 114),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R (R Z5288 u87 87) u109 109) u120 120),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2639,(R (R Z6232 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3586,Z7246,Z3586,Z3586⟩⟩,⟨⟨Z970,(R (R (R Z4793 u14 14) u78 78) u114 114),Z970,Z970⟩,⟨(R u46 Z1942 46),(R (R Z5465 u91 91) u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2760 53),Z6716,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3830,(R (R Z7452 u64 64) u128 128),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3875,Z7513,(R u1 Z9 1)⟩,⟨(R u68 Z1016 68),(R (R Z4816 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2003,Z5523,Z2003,Z2003⟩,⟨(R u117 Z2846 117),Z6780,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4130 u91 91),(R (R Z7767 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z4892 u14 14) u78 78) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2210 u44 44),(R (R Z5728 u109 109) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3014 57),Z6949,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z440,Z4478,Z440,Z440⟩,⟨Z1498,(R (R Z5200 u87 87) u109 109),Z1498,Z1498⟩,⟨Z2413,Z5982,Z2413,Z2413⟩,⟨Z3373,Z7142,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z721 15),Z4702,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1765,Z5333,Z1765,Z1765⟩,⟨Z2684,Z6350,Z2684,Z2684⟩,⟨Z3680,(R (R Z7291 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3985 u14 14) u78 78),(R (R Z7566 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1093,(R (R Z4844 u14 14) u78 78),Z1093,Z1093⟩,⟨Z2026,Z5557,Z2026,Z2026⟩,⟨(R u57 Z2925 57),Z6823,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4222 u87 87) u109 109),(R (R Z7822 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1326,Z5076,Z1326,Z1326⟩,⟨(R u108 Z2270 108),(R Z5770 u120 120),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3087,(R (R Z6991 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z512 15),Z4550,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1541 96),(R Z5226 u87 87),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2452 u79 79),Z6078,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3470,Z7180,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4763 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),Z5398,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),Z6470,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3738,Z7334,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4009 u14 14) u78 78),(R (R Z7631 u64 64) u128 128),Z88⟩,⟨Z1127,(R (R (R Z4860 u14 14) u78 78) u109 109),Z1127,Z1127⟩,⟨Z2058,(R Z5664 u109 109),Z2058,Z2058⟩,⟨(R u121 Z2941 121),Z6886,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4283 u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1363,Z5108,Z1363,Z1363⟩,⟨(R u108 Z2291 108),(R Z5796 u114 114),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7034,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4614,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1633 96),(R Z5265 u87 87),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6166 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3550,Z7212,Z3550,Z3550⟩⟩,⟨⟨(R Z915 u114 114),(R (R (R (R Z4780 u14 14) u78 78) u87 87) u120 120),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u53 Z1879 53),(R (R Z5446 u91 91) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),Z6642,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3792,Z7395,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4033 u14 14) u78 78) u120 120),(R (R Z7677 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1192,(R (R (R Z4876 u14 14) u78 78) u109 109),Z1192,Z1192⟩,⟨(R u121 Z2112 121),(R (R Z5694 u114 114) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2973 121),Z6917,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z384,(R Z4362 u91 91),Z384,Z384⟩,⟨(R u96 Z1438 96),Z5156,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u46 Z2356 46),(R (R Z5834 u109 109) u120 120),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R Z3260 u128 128),Z7084,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4660 u120 120),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u65 Z1689 65),(R Z5296 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,Z6250,Z2660,Z2660⟩,⟨Z3594,(R (R Z7256 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4798 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1971 u110 110),(R Z5471 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2787 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3835,(R (R Z7467 u64 64) u128 128),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,Z7523,(R u1 Z14 1)⟩,⟨(R u53 Z1036 53),(R (R (R Z4820 u14 14) u78 78) u114 114),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2010,(R Z5528 u120 120),Z2010,Z2010⟩,⟨Z2878,Z6790,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z214 65),(R Z4166 u114 114),(R (R Z7786 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1300,(R (R Z4896 u14 14) u78 78),Z1300,Z1300⟩,⟨(R u108 Z2216 108),Z5736,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z3028 121),Z6962,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4494,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1507,(R Z5207 u87 87),Z1507,Z1507⟩,⟨(R u15 Z2417 15),Z6018,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3380,Z7155,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z725 15),Z4722,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1790,Z5356,Z1790,Z1790⟩,⟨(R (R Z2713 u114 114) u120 120),Z6374,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3690,Z7296,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3990 u14 14) u78 78) u91 91),(R (R Z7577 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1107,(R (R Z4848 u14 14) u78 78),Z1107,Z1107⟩,⟨Z2030,(R Z5568 u120 120),Z2030,Z2030⟩,⟨(R u57 Z2929 57),Z6836,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4237 u87 87) u120 120),(R (R Z7842 u64 64) u128 128),(R u15 Z289 15)⟩,⟨Z1335,Z5081,Z1335,Z1335⟩,⟨(R u108 Z2274 108),(R Z5778 u114 114),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3094 108),Z7003,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z543 u91 91),Z4562,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1564,(R Z5232 u87 87),Z1564,Z1564⟩,⟨(R u46 Z2458 46),(R (R Z6100 u64 64) u128 128),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3491,Z7186,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4767 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),(R (R Z5404 u114 114) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),(R (R Z6491 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3756,Z7351,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4016 u14 14) u78 78),Z7640,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1134,(R (R (R Z4864 u14 14) u78 78) u120 120),Z1134,Z1134⟩,⟨(R Z2077 u120 120),(R Z5674 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2945 121),Z6901,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4298 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1394,Z5127,Z1394,Z1394⟩,⟨(R u46 Z2296 46),(R Z5812 u120 120),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R Z3209 u110 110),Z7038,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u108 (R u68 Z587 68) 108),(R (R Z4625 u109 109) u114 114),(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨(R u96 Z1638 96),(R (R Z5273 u87 87) u120 120),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2581,Z6194,Z2581,Z2581⟩,⟨Z3570,(R (R Z7226 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨Z935,(R (R (R Z4784 u14 14) u78 78) u91 91),Z935,Z935⟩,⟨(R u117 Z1903 117),(R (R Z5450 u91 91) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),Z6666,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3805,Z7421,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4037 u14 14) u78 78),(R (R Z7696 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R Z1208 u32 32),(R (R (R Z4880 u14 14) u78 78) u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2125 121),Z5699,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2979 121),Z6924,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4378,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1455,(R Z5169 u109 109),Z1455,Z1455⟩,⟨(R u46 Z2365 46),(R Z5838 u114 114),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3325,Z7093,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z709 15),(R Z4676 u114 114),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u65 Z1700 65),(R (R Z5303 u87 87) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R (R Z6289 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3602,(R (R Z7264 u64 64) u128 128),Z3602,Z3602⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1975 u110 110),(R (R Z5481 u91 91) u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2807 53),Z6745,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3841,(R (R Z7487 u64 64) u128 128),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R (R Z7538 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u117 Z1058 117),(R (R Z4824 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2016,Z5540,Z2016,Z2016⟩,⟨(R Z2883 u64 64),Z6800,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z228,(R Z4190 u87 87),Z7800,Z228⟩,⟨Z1311,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1311,Z1311⟩,⟨(R u108 Z2222 108),Z5750,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3050 u91 91),(R (R Z6970 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z490,Z4508,Z490,Z490⟩,⟨(R u96 Z1527 96),(R (R Z5212 u87 87) u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u15 Z2421 15),Z6034,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3415,(R (R Z7171 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z758,(R (R Z4754 u14 14) u78 78),Z758,Z758⟩,⟨Z1808,Z5368,Z1808,Z1808⟩,⟨(R Z2717 u120 120),Z6402,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3716,Z7304,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3996 u14 14) u78 78),Z7586,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1115,(R (R Z4852 u14 14) u78 78),Z1115,Z1115⟩,⟨Z2036,(R Z5582 u120 120),Z2036,Z2036⟩,⟨(R u121 Z2933 121),Z6853,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4245 u87 87),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1339,(R Z5092 u91 91),Z1339,Z1339⟩,⟨(R u108 Z2280 108),(R Z5785 u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7009,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4570,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1568,(R Z5248 u87 87),Z1568,Z1568⟩,⟨(R u108 Z2485 108),Z6114,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3534,Z7192,Z3534,Z3534⟩⟩,⟨⟨Z885,(R (R (R Z4772 u14 14) u78 78) u87 87),Z885,Z885⟩,⟨(R u68 Z1857 68),(R Z5412 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2739 117),(R (R Z6529 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3776,(R (R Z7361 u64 64) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4024 u14 14) u78 78),Z7649,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1150,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1150,Z1150⟩,⟨(R Z2081 u120 120),(R (R Z5681 u109 109) u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2949 57),Z6907,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4316 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1409,Z5135,Z1409,Z1409⟩,⟨Z2308,(R Z5821 u109 109),Z2308,Z2308⟩,⟨(R Z3234 u64 64),(R (R Z7052 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z599,(R Z4638 u109 109),Z599,Z599⟩,⟨(R u96 Z1646 96),(R (R Z5281 u87 87) u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2585,Z6222,Z2585,Z2585⟩,⟨Z3579,(R (R Z7237 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z4789 u14 14) u78 78),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1924,(R Z5457 u91 91),Z1924,Z1924⟩,⟨(R u53 Z2756 53),(R (R Z6708 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3826,(R (R Z7433 u64 64) u128 128),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4041 u14 14) u78 78),(R (R Z7722 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1235,(R (R Z4884 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u108 Z2164 108),Z5708,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3000 57),Z6934,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4402,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1472,Z5176,Z1472,Z1472⟩,⟨Z2404,Z5931,Z2404,Z2404⟩,⟨Z3339,Z7108,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z713 15),(R Z4684 u114 114),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1729,(R (R Z5319 u91 91) u109 109),Z1729,Z1729⟩,⟨Z2670,Z6302,Z2670,Z2670⟩,⟨Z3633,Z7272,Z3633,Z3633⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,(R (R Z5486 u91 91) u109 109),Z1984,Z1984⟩,⟨(R u53 Z2817 53),Z6753,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3860,Z7499,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,Z7510,(R u1 Z5 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2000,(R Z5507 u91 91),Z2000,Z2000⟩,⟨(R u53 Z2822 53),Z6764,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4048 u14 14) u78 78),(R (R Z7747 u64 64) u128 128),(R u1 Z182 1)⟩,⟨(R u121 Z1270 121),(R (R (R Z4889 u14 14) u78 78) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2187 u110 110),Z5724,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3011 57),Z6943,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4470,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1495,Z5192,Z1495,Z1495⟩,⟨(R u15 Z2410 15),Z5970,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3357,(R (R Z7127 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z718 15),(R Z4696 u120 120),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1762 u114 114),Z5329,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2679,Z6342,Z2679,Z2679⟩,⟨Z3645,Z7281,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3980 u14 14) u78 78),Z7555,(R u65 Z25 65)⟩,⟨Z1087,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1087,Z1087⟩,⟨Z2023,Z5549,Z2023,Z2023⟩,⟨(R u57 Z2920 57),(R (R Z6817 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z264,(R Z4210 u87 87),(R (R Z7816 u64 64) u128 128),Z264⟩,⟨Z1320,(R Z5061 u87 87),Z1320,Z1320⟩,⟨Z2234,(R Z5763 u109 109),Z2234,Z2234⟩,⟨(R Z3076 u44 44),(R (R Z6981 u64 64) u128 128),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4538 u120 120),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1535,(R (R Z5219 u87 87) u91 91),Z1535,Z1535⟩,⟨(R (R Z2449 u79 79) u109 109),Z6058,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3427,Z7177,Z3427,Z3427⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1818,(R Z5394 u109 109),Z1818,Z1818⟩,⟨(R u53 Z2724 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3733,(R (R Z7319 u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4005 u14 14) u78 78),(R (R Z7604 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1124,(R (R Z4857 u14 14) u78 78),Z1124,Z1124⟩,⟨Z2052,(R Z5659 u120 120),Z2052,Z2052⟩,⟨(R u121 Z2938 121),(R (R Z6883 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4274,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1352,Z5104,Z1352,Z1352⟩,⟨(R u108 Z2287 108),(R (R Z5792 u109 109) u120 120),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7021 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4594,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u15 Z1573 15),(R Z5255 u87 87),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2507,Z6146,Z2507,Z2507⟩,⟨Z3542,(R (R Z7201 u64 64) u128 128),Z3542,Z3542⟩⟩,⟨⟨Z911,(R (R (R Z4777 u14 14) u78 78) u87 87),Z911,Z911⟩,⟨(R u108 (R u68 Z1864 68) 108),(R Z5429 u91 91),(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨(R u117 Z2744 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3787,Z7380,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4029 u14 14) u78 78),Z7661,(R u68 Z163 68)⟩,⟨Z1182,(R (R Z4873 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z5691,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2954 57),Z6914,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4354 u91 91) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1433 96),Z5146,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u46 Z2351 46),(R (R Z5828 u109 109) u120 120),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3257,Z7079,Z3257,Z3257⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4654,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5290 u87 87) u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2646,Z6234,Z2646,Z2646⟩,⟨Z3589,(R (R Z7247 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1954,(R (R Z5467 u91 91) u114 114),Z1954,Z1954⟩,⟨(R u53 Z2761 53),Z6717,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3831,Z7458,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3876,Z7514,(R u1 Z11 1)⟩,⟨Z1018,(R (R Z4817 u14 14) u78 78),Z1018,Z1018⟩,⟨Z2007,(R Z5524 u109 109),Z2007,Z2007⟩,⟨Z2866,Z6781,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z208 65),Z4134,(R (R Z7768 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R Z1282 u91 91),(R (R (R Z4893 u14 14) u78 78) u114 114),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2212 u44 44),(R Z5730 u109 109),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3015 57),Z6956,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4482 u109 109),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1499,(R Z5201 u87 87),Z1499,Z1499⟩,⟨(R u15 Z2414 15),Z5986,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3375,(R (R Z7144 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z722 15),Z4704,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1782,(R Z5336 u120 120),Z1782,Z1782⟩,⟨Z2691,Z6354,Z2691,Z2691⟩,⟨Z3682,(R (R Z7292 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3986 u14 14) u78 78),Z7567,(R u65 Z29 65)⟩,⟨Z1098,(R (R (R Z4845 u14 14) u78 78) u120 120),Z1098,Z1098⟩,⟨Z2027,(R Z5559 u109 109),Z2027,Z2027⟩,⟨(R u57 Z2926 57),Z6827,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4226 u87 87),(R (R Z7831 u64 64) u128 128),(R Z279 u78 78)⟩,⟨Z1328,Z5077,Z1328,Z1328⟩,⟨(R u108 Z2271 108),Z5772,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3088 108),Z6998,(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩,⟨⟨Z517,Z4554,Z517,Z517⟩,⟨Z1544,(R (R Z5227 u87 87) u109 109),Z1544,Z1544⟩,⟨(R (R Z2453 u79 79) u109 109),Z6090,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3471,Z7181,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),(R Z5399 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),Z6486,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3739,Z7340,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4010 u14 14) u78 78),(R (R Z7632 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1128,(R (R Z4861 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2060,Z5665,Z2060,Z2060⟩,⟨(R u121 Z2942 121),Z6898,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4286,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1364,(R Z5111 u120 120),Z1364,Z1364⟩,⟨(R u108 Z2292 108),(R Z5798 u120 120),(R u108 Z2292 108),(R u108 Z2292 108)⟩,⟨(R Z3206 u128 128),(R (R Z7035 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u108 (R u68 Z581 68) 108),Z4618,(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨(R u96 Z1634 96),(R Z5267 u87 87),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6170,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3563,(R (R Z7214 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R Z916 u114 114),(R (R (R Z4781 u14 14) u78 78) u87 87),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u53 Z1885 53),(R Z5447 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2749 117),Z6646,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3799,(R (R Z7396 u64 64) u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4034 u14 14) u78 78) u120 120),(R (R Z7686 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1195,(R (R (R (R Z4877 u14 14) u78 78) u109 109) u114 114),Z1195,Z1195⟩,⟨(R u121 Z2117 121),(R Z5695 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2975 121),Z6920,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z387,(R Z4363 u91 91),Z387,Z387⟩,⟨(R u96 Z1439 96),Z5158,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u46 Z2359 46),(R Z5835 u109 109),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R Z3261 u128 128),Z7086,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4662,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u65 Z1692 65),(R (R Z5298 u87 87) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,Z6266,Z2661,Z2661⟩,⟨Z3595,Z7259,Z3595,Z3595⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1972 u110 110),(R (R Z5473 u91 91) u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2788 117),Z6733,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3837,(R (R Z7473 u64 64) u128 128),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,Z7528,(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R (R Z4821 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2011,Z5531,Z2011,Z2011⟩,⟨(R Z2880 u64 64),(R (R Z6792 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4174 u120 120),(R (R Z7795 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1302,(R (R Z4897 u14 14) u78 78),Z1302,Z1302⟩,⟨(R u108 Z2217 108),Z5737,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u121 Z3036 121),Z6965,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z476,(R Z4498 u120 120),Z476,Z476⟩,⟨Z1509,(R (R Z5208 u87 87) u91 91),Z1509,Z1509⟩,⟨Z2418,Z6022,Z2418,Z2418⟩,⟨Z3382,Z7156,Z3382,Z3382⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4751 u14 14) u78 78) u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1797,Z5362,Z1797,Z1797⟩,⟨(R (R Z2714 u114 114) u120 120),Z6378,(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩,⟨Z3691,Z7297,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3992 u14 14) u78 78) u91 91),Z7578,(R u65 Z33 65)⟩,⟨Z1110,(R (R Z4849 u14 14) u78 78),Z1110,Z1110⟩,⟨Z2032,Z5570,Z2032,Z2032⟩,⟨(R u121 Z2930 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4238 u87 87) u120 120),(R (R Z7852 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1336,Z5087,Z1336,Z1336⟩,⟨(R u108 Z2276 108),(R Z5779 u120 120),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u108 Z3098 108),Z7006,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4564,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u15 Z1565 15),(R Z5233 u87 87),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2463,Z6102,Z2463,Z2463⟩,⟨Z3493,(R (R Z7187 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4768 u14 14) u78 78) u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),(R Z5405 u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),Z6494,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3762,(R (R Z7352 u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4017 u14 14) u78 78) u109 109),Z7641,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1135,(R (R Z4865 u14 14) u78 78),Z1135,Z1135⟩,⟨Z2078,(R Z5676 u120 120),Z2078,Z2078⟩,⟨Z2946,Z6902,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z353 4),Z4306,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1398,Z5129,Z1398,Z1398⟩,⟨(R u46 Z2299 46),(R Z5813 u120 120),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3211,Z7042,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4626 u109 109) u114 114),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1640 96),(R Z5275 u87 87),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2582,Z6206,Z2582,Z2582⟩,⟨Z3574,Z7227,Z3574,Z3574⟩⟩,⟨⟨Z941,(R (R Z4785 u14 14) u78 78),Z941,Z941⟩,⟨(R u117 Z1907 117),(R Z5451 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,(R (R Z6670 u64 64) u128 128),Z2753,Z2753⟩,⟨Z3806,(R (R Z7422 u64 64) u128 128),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4038 u14 14) u78 78),Z7702,(R u68 Z171 68)⟩,⟨(R u96 Z1219 96),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2136,Z5701,Z2136,Z2136⟩,⟨(R u121 Z2982 121),Z6929,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4382,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1469,(R Z5170 u109 109),Z1469,Z1469⟩,⟨(R u46 (R Z2370 u14 14) 46),(R (R Z5839 u114 114) u120 120),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3331,(R (R Z7094 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4678 u114 114) u120 120),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1706,(R Z5304 u87 87),Z1706,Z1706⟩,⟨Z2666,(R (R Z6290 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3603,Z7266,Z3603,Z3603⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1976 u110 110),(R (R (R Z5482 u91 91) u109 109) u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2808 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3854,(R (R Z7488 u64 64) u128 128),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,Z7540,(R u65 Z21 65)⟩,⟨(R u117 Z1059 117),(R (R Z4825 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2018,Z5542,Z2018,Z2018⟩,⟨(R u57 Z2914 57),Z6803,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4194 u87 87) u91 91),(R (R Z7802 u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1313,(R (R Z4901 u14 14) u78 78),Z1313,Z1313⟩,⟨(R u108 Z2223 108),(R Z5753 u109 109),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3052,Z6971,Z3052,Z3052⟩⟩,⟨⟨(R Z491 u78 78),Z4514,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u96 Z1528 96),(R (R (R Z5214 u87 87) u91 91) u109 109),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2432,Z6038,Z2432,Z2432⟩,⟨Z3417,(R (R Z7172 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4756 u14 14) u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1813,Z5371,Z1813,Z1813⟩,⟨(R (R Z2718 u114 114) u120 120),Z6418,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩,⟨Z3718,Z7305,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4001 u14 14) u78 78),(R (R Z7587 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1116,(R (R (R Z4853 u14 14) u78 78) u114 114),Z1116,Z1116⟩,⟨Z2038,Z5586,Z2038,Z2038⟩,⟨(R u121 Z2934 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4246 u87 87),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1340,(R (R Z5094 u91 91) u109 109),Z1340,Z1340⟩,⟨(R u108 Z2281 108),Z5786,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7010,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4574 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u15 Z1569 15),(R (R Z5250 u87 87) u109 109),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u108 Z2487 108),Z6118,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3536,Z7193,Z3536,Z3536⟩⟩,⟨⟨Z888,(R (R (R Z4773 u14 14) u78 78) u87 87),Z888,Z888⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5417,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u117 Z2740 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3778,Z7364,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4025 u14 14) u78 78) u114 114),Z7650,(R u4 Z158 4)⟩,⟨Z1151,(R (R Z4869 u14 14) u78 78),Z1151,Z1151⟩,⟨(R Z2082 u120 120),(R (R Z5683 u109 109) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2950 57),Z6908,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4330 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1415 u32 32),Z5136,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2313,(R Z5822 u109 109),Z2313,Z2313⟩,⟨(R Z3235 u64 64),Z7053,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4642 u109 109),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u96 Z1649 96),(R (R Z5285 u87 87) u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2623,Z6226,Z2623,Z2623⟩,⟨Z3582,Z7238,Z3582,Z3582⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4790 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u46 Z1935 46),(R Z5461 u91 91),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2757 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3827,Z7441,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4042 u14 14) u78 78),(R (R Z7731 u64 64) u128 128),Z175⟩,⟨(R u57 Z1239 57),(R (R (R Z4885 u14 14) u78 78) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2166 108),(R Z5709 u109 109),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z3001 57),Z6935,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4406 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1473,(R Z5182 u114 114),Z1473,Z1473⟩,⟨(R u15 Z2405 15),Z5954,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3341,(R (R Z7117 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z714 15),(R Z4686 u114 114),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1734,(R Z5322 u91 91),Z1734,Z1734⟩,⟨Z2671,Z6306,Z2671,Z2671⟩,⟨Z3635,Z7275,Z3635,Z3635⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1986,(R (R Z5487 u91 91) u109 109),Z1986,Z1986⟩,⟨(R u53 Z2818 53),Z6758,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3861,(R (R Z7500 u64 64) u128 128),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R (R Z7511 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u68 Z1013 68),(R (R Z4814 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2001,Z5521,Z2001,Z2001⟩,⟨(R u117 Z2843 117),Z6776,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4122 u87 87),(R (R Z7753 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u121 Z1271 121),(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,(R Z5725 u109 109),Z2189,Z2189⟩,⟨(R u57 Z3012 57),Z6944,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4474,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1496,(R (R Z5193 u87 87) u91 91),Z1496,Z1496⟩,⟨(R u15 Z2411 15),Z5974,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3359,Z7128,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z719 15),Z4698,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1763 u114 114),Z5330,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2680,(R (R Z6346 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3647,(R (R Z7282 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z3982 u14 14) u78 78) u87 87),(R (R Z7556 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1088,(R (R Z4842 u14 14) u78 78),Z1088,Z1088⟩,⟨Z2024,(R Z5551 u109 109),Z2024,Z2024⟩,⟨(R u57 Z2921 57),Z6818,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z270,(R Z4214 u87 87),(R (R Z7817 u64 64) u128 128),Z270⟩,⟨Z1322,(R Z5066 u87 87),Z1322,Z1322⟩,⟨Z2241,(R (R Z5764 u109 109) u120 120),Z2241,Z2241⟩,⟨(R (R Z3078 u44 44) u64 64),Z6983,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4540 u120 120),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u96 Z1537 96),(R (R Z5220 u87 87) u91 91),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6074,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3462,Z7178,Z3462,Z3462⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4761 u14 14) u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1822 4),(R Z5395 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),Z6450,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3735,(R (R Z7331 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4006 u14 14) u78 78),(R (R Z7617 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1125,(R (R Z4858 u14 14) u78 78),Z1125,Z1125⟩,⟨Z2056,Z5660,Z2056,Z2056⟩,⟨(R u121 Z2939 121),Z6884,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4281 u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1358,Z5105,Z1358,Z1358⟩,⟨(R u108 Z2289 108),(R Z5794 u109 109),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R Z3180 u64 64),Z7025,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4602,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1583 96),(R (R Z5260 u87 87) u109 109),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6158,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3543,Z7204,Z3543,Z3543⟩⟩,⟨⟨(R Z913 u114 114),(R (R (R (R Z4778 u14 14) u78 78) u87 87) u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1871,(R Z5430 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2745 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3789,Z7386,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4031 u14 14) u78 78),(R (R Z7666 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1186,(R (R Z4874 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u57 Z2100 57),Z5692,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2955 57),Z6915,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4358 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1435,(R Z5153 u120 120),Z1435,Z1435⟩,⟨(R u46 Z2353 46),(R Z5830 u109 109),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R Z3258 u128 128),(R (R Z7081 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4656,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5292 u87 87) u114 114),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2649,Z6238,Z2649,Z2649⟩,⟨Z3591,Z7248,Z3591,Z3591⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4796 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,(R (R Z5469 u91 91) u120 120),Z1963,Z1963⟩,⟨(R u53 Z2762 53),Z6719,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3832,Z7459,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R (R Z7521 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u53 Z1027 53),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2008,Z5525,Z2008,Z2008⟩,⟨Z2872,Z6782,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z212 65),Z4142,(R (R Z7775 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1288,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1288,Z1288⟩,⟨(R Z2214 u44 44),(R Z5731 u109 109),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u121 Z3026 121),Z6957,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4488,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1500,(R (R Z5204 u87 87) u120 120),Z1500,Z1500⟩,⟨Z2415,Z6002,Z2415,Z2415⟩,⟨Z3376,Z7146,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z723 15),(R Z4713 u120 120),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1787,Z5339,Z1787,Z1787⟩,⟨Z2700,Z6358,Z2700,Z2700⟩,⟨Z3684,Z7294,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3987 u14 14) u78 78),Z7575,(R u65 Z30 65)⟩,⟨Z1103,(R (R Z4846 u14 14) u78 78),Z1103,Z1103⟩,⟨Z2028,(R (R Z5562 u109 109) u120 120),Z2028,Z2028⟩,⟨(R u57 Z2927 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4230 u87 87) u114 114),(R (R Z7832 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1330,Z5078,Z1330,Z1330⟩,⟨(R u108 Z2272 108),(R (R Z5775 u114 114) u120 120),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3092 108),Z6999,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4558 u109 109),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1551 u78 78),(R Z5228 u87 87),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2454,Z6094,Z2454,Z2454⟩,⟨Z3472,Z7182,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4765 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1834 4),Z5401,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3741,(R (R Z7342 u64 64) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4011 u14 14) u78 78),Z7633,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1130,(R (R (R Z4862 u14 14) u78 78) u114 114),Z1130,Z1130⟩,⟨Z2065,Z5670,Z2065,Z2065⟩,⟨(R u121 Z2943 121),Z6899,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4290 u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1366,Z5113,Z1366,Z1366⟩,⟨(R u108 Z2293 108),Z5800,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7036 u64 64) u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4622 u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1635 96),(R (R Z5269 u87 87) u109 109),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6174,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3566,Z7217,Z3566,Z3566⟩⟩,⟨⟨Z917,(R (R (R Z4782 u14 14) u78 78) u87 87),Z917,Z917⟩,⟨(R u53 Z1888 53),(R (R Z5448 u91 91) u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2750 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3801,(R (R Z7397 u64 64) u128 128),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4035 u14 14) u78 78) u120 120),(R (R Z7687 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z4878 u14 14) u78 78) u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2119 121),(R Z5697 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2976 121),Z6921,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4366 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1444 u91 91),(R Z5165 u109 109),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u46 Z2360 46),(R Z5836 u109 109),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3263,Z7087,Z3263,Z3263⟩⟩,⟨⟨(R u15 Z707 15),Z4668,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u65 Z1694 65),(R (R (R Z5299 u87 87) u114 114) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,Z6270,Z2662,Z2662⟩,⟨Z3596,Z7262,Z3596,Z3596⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1973,(R Z5476 u91 91),Z1973,Z1973⟩,⟨(R u117 Z2789 117),Z6734,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3839,(R (R Z7478 u64 64) u128 128),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R (R Z7530 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u53 Z1039 53),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2012,Z5535,Z2012,Z2012⟩,⟨(R Z2881 u64 64),Z6795,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),Z4178,(R (R Z7796 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1305,(R (R (R Z4898 u14 14) u78 78) u120 120),Z1305,Z1305⟩,⟨(R u108 Z2220 108),Z5744,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z3037 121),Z6968,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4502,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1518,(R (R Z5210 u87 87) u91 91),Z1518,Z1518⟩,⟨(R u15 Z2419 15),(R (R Z6026 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3412,Z7160,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4752 u14 14) u78 78),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1803,(R Z5365 u109 109),Z1803,Z1803⟩,⟨(R (R Z2715 u114 114) u120 120),Z6394,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3692,Z7298,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3993 u14 14) u78 78),Z7579,(R u65 Z34 65)⟩,⟨Z1113,(R (R Z4850 u14 14) u78 78),Z1113,Z1113⟩,⟨Z2033,(R (R Z5573 u114 114) u120 120),Z2033,Z2033⟩,⟨(R u121 Z2931 121),Z6845,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z304,(R (R Z4239 u87 87) u120 120),Z304,Z304⟩,⟨Z1337,(R Z5090 u91 91),Z1337,Z1337⟩,⟨(R u108 Z2278 108),Z5781,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3100 u128 128),Z7007,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4565 u114 114),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1566,(R Z5234 u87 87),Z1566,Z1566⟩,⟨(R u46 Z2469 46),Z6106,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3505,Z7190,Z3505,Z3505⟩⟩,⟨⟨Z864,(R (R (R (R Z4769 u14 14) u78 78) u87 87) u91 91),Z864,Z864⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z5408 u120 120),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u117 Z2737 117),Z6506,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3763,Z7353,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4018 u14 14) u78 78) u109 109),(R (R Z7642 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1137,(R (R Z4866 u14 14) u78 78),Z1137,Z1137⟩,⟨(R Z2079 u120 120),Z5677,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2947 57),Z6905,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4310,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1403,(R Z5130 u109 109),Z1403,Z1403⟩,⟨(R u46 Z2302 46),(R (R Z5817 u109 109) u114 114),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R Z3232 u64 64),Z7047,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u108 (R u68 Z590 68) 108),(R Z4630 u109 109),(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,⟨(R u96 Z1643 96),(R Z5276 u87 87),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2583,Z6210,Z2583,Z2583⟩,⟨Z3575,Z7229,Z3575,Z3575⟩⟩,⟨⟨Z947,(R (R Z4787 u14 14) u78 78),Z947,Z947⟩,⟨(R u117 Z1909 117),(R Z5453 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2754 53),Z6702,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3809,Z7428,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4039 u14 14) u78 78),(R (R Z7704 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u96 Z1222 96),(R (R (R Z4882 u14 14) u78 78) u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u46 Z2141 46),(R Z5704 u120 120),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R Z2998 u114 114),(R (R Z6931 u64 64) u128 128),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u65 Z415 65),Z4386,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1470,(R Z5171 u109 109),Z1470,Z1470⟩,⟨Z2401,(R Z5843 u120 120),Z2401,Z2401⟩,⟨Z3335,(R (R Z7106 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4680 u114 114) u120 120),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1712,(R (R Z5308 u87 87) u120 120),Z1712,Z1712⟩,⟨Z2667,(R (R Z6292 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3613,Z7269,Z3613,Z3613⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1977,(R (R Z5483 u91 91) u109 109),Z1977,Z1977⟩,⟨(R u53 Z2809 53),Z6748,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3858,Z7493,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,Z7544,(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),(R (R Z4838 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2020,(R Z5543 u109 109),Z2020,Z2020⟩,⟨(R u57 Z2916 57),Z6804,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4198 u87 87),Z7805,(R Z250 u14 14)⟩,⟨Z1316,(R (R Z4902 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u108 Z2224 108),(R Z5757 u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3073 u44 44) u64 64),Z6976,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R Z492 u78 78),Z4518,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u96 Z1530 96),(R (R Z5215 u87 87) u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2433,Z6042,Z2433,Z2433⟩,⟨Z3418,Z7173,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4757 u14 14) u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1814,(R Z5374 u109 109),Z1814,Z1814⟩,⟨(R u53 Z2721 53),Z6422,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3719,(R (R Z7306 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4002 u14 14) u78 78),Z7588,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1118,(R (R Z4854 u14 14) u78 78),Z1118,Z1118⟩,⟨Z2040,Z5656,Z2040,Z2040⟩,⟨(R u121 Z2935 121),(R (R Z6862 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z4248 u87 87),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1346,(R Z5095 u91 91),Z1346,Z1346⟩,⟨(R u108 Z2282 108),Z5787,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7013,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4584,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u15 Z1570 15),(R Z5251 u87 87),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2489,Z6126,Z2489,Z2489⟩,⟨Z3538,Z7194,Z3538,Z3538⟩⟩,⟨⟨Z890,(R (R (R Z4774 u14 14) u78 78) u87 87),Z890,Z890⟩,⟨(R u68 Z1860 68),(R Z5419 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3780,Z7367,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4026 u14 14) u78 78) u114 114),(R (R Z7651 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1153,(R (R (R Z4870 u14 14) u78 78) u114 114),Z1153,Z1153⟩,⟨Z2083,(R Z5685 u109 109),Z2083,Z2083⟩,⟨(R u57 Z2951 57),Z6909,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4338 u91 91) u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1418,Z5137,Z1418,Z1418⟩,⟨Z2321,(R (R Z5823 u109 109) u114 114),Z2321,Z2321⟩,⟨Z3237,Z7065,Z3237,Z3237⟩⟩,⟨⟨(R u15 Z615 15),(R Z4644 u109 109),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R (R Z5286 u87 87) u109 109) u114 114),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2634,(R (R Z6229 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3583,Z7242,Z3583,Z3583⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R (R Z4791 u14 14) u78 78) u109 109),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1937,(R Z5462 u91 91),Z1937,Z1937⟩,⟨(R u53 Z2758 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3828,(R (R Z7443 u64 64) u128 128),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4043 u14 14) u78 78),(R (R Z7732 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),(R (R Z4886 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2176 108),(R Z5713 u120 120),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u57 Z3002 57),Z6936,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4410,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,(R Z5188 u120 120),Z1476,Z1476⟩,⟨Z2407,Z5958,Z2407,Z2407⟩,⟨Z3352,Z7119,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z715 15),(R Z4690 u114 114),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1743,(R (R Z5323 u91 91) u120 120),Z1743,Z1743⟩,⟨Z2672,Z6322,Z2672,Z2672⟩,⟨Z3641,Z7276,Z3641,Z3641⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1990,(R (R Z5488 u91 91) u114 114),Z1990,Z1990⟩,⟨(R u53 Z2819 53),Z6761,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3862,Z7501,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,Z7512,(R u1 Z8 1)⟩,⟨(R u68 Z1015 68),(R (R Z4815 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2002,Z5522,Z2002,Z2002⟩,⟨(R u117 Z2844 117),Z6779,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4126,(R (R Z7758 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z4891 u14 14) u78 78) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R (R Z5726 u109 109) u114 114),Z2207,Z2207⟩,⟨(R u57 Z3013 57),(R (R Z6945 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z436,Z4476,Z436,Z436⟩,⟨Z1497,(R Z5194 u87 87),Z1497,Z1497⟩,⟨Z2412,Z5978,Z2412,Z2412⟩,⟨Z3372,(R (R Z7136 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z720 15),Z4700,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R Z1764 u114 114),(R Z5332 u109 109),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2683,(R (R Z6348 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3651,Z7290,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3984 u14 14) u78 78) u87 87),(R (R Z7565 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1090,(R (R (R Z4843 u14 14) u78 78) u114 114),Z1090,Z1090⟩,⟨Z2025,(R Z5555 u120 120),Z2025,Z2025⟩,⟨(R u57 Z2922 57),Z6821,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4218 u87 87),Z7821,(R Z275 u78 78)⟩,⟨Z1325,(R (R Z5069 u87 87) u120 120),Z1325,Z1325⟩,⟨(R u108 Z2269 108),(R Z5766 u109 109),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3086 108),Z6990,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u15 Z506 15),Z4546,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u96 Z1539 96),(R Z5223 u87 87),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2451 u79 79) u109 109),Z6077,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3465,Z7179,Z3465,Z3465⟩⟩,⟨⟨Z811,(R (R (R Z4762 u14 14) u78 78) u114 114),Z811,Z811⟩,⟨(R u4 Z1825 4),(R Z5396 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),Z6466,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3737,Z7332,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4008 u14 14) u78 78),(R (R Z7622 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1126,(R (R Z4859 u14 14) u78 78),Z1126,Z1126⟩,⟨Z2057,Z5662,Z2057,Z2057⟩,⟨(R u121 Z2940 121),Z6885,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4282 u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1361,(R Z5107 u109 109),Z1361,Z1361⟩,⟨(R u108 Z2290 108),(R Z5795 u109 109),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3202,(R (R Z7026 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u68 Z577 68),(R Z4606 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5261 u87 87),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6162,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3546,Z7205,Z3546,Z3546⟩⟩,⟨⟨(R Z914 u114 114),(R (R (R Z4779 u14 14) u78 78) u87 87),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u53 Z1874 53),(R Z5443 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),Z6630,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3791,(R (R Z7387 u64 64) u128 128),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4032 u14 14) u78 78),(R (R Z7672 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1189,(R (R Z4875 u14 14) u78 78),Z1189,Z1189⟩,⟨(R u57 Z2102 57),(R Z5693 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2956 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4361 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1436,Z5155,Z1436,Z1436⟩,⟨(R u46 Z2354 46),(R (R Z5833 u109 109) u120 120),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R Z3259 u128 128),Z7083,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4658 u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),(R (R Z5294 u87 87) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,Z6242,Z2659,Z2659⟩,⟨Z3593,Z7254,Z3593,Z3593⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4797 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1966,(R Z5470 u91 91),Z1966,Z1966⟩,⟨(R u53 Z2763 53),Z6721,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3833,(R (R Z7460 u64 64) u128 128),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,Z7522,(R u1 Z13 1)⟩,⟨(R u53 Z1032 53),(R (R Z4819 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2009,(R Z5526 u114 114),Z2009,Z2009⟩,⟨Z2875,Z6787,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z213 65),Z4150,(R (R Z7781 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1299,(R (R Z4895 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2215,(R Z5734 u120 120),Z2215,Z2215⟩,⟨(R u121 Z3027 121),(R (R Z6958 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z464,(R Z4490 u114 114),Z464,Z464⟩,⟨Z1505,(R Z5205 u87 87),Z1505,Z1505⟩,⟨(R u15 Z2416 15),Z6006,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3378,(R (R Z7151 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z724 15),(R Z4714 u120 120),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1789,Z5352,Z1789,Z1789⟩,⟨Z2701,Z6362,Z2701,Z2701⟩,⟨Z3686,Z7295,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3988 u14 14) u78 78),Z7576,(R u65 Z31 65)⟩,⟨Z1105,(R (R Z4847 u14 14) u78 78),Z1105,Z1105⟩,⟨Z2029,(R Z5564 u109 109),Z2029,Z2029⟩,⟨(R u57 Z2928 57),Z6831,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z281,(R Z4234 u87 87),(R (R Z7841 u64 64) u128 128),Z281⟩,⟨Z1331,(R Z5080 u109 109),Z1331,Z1331⟩,⟨(R u108 Z2273 108),(R Z5777 u114 114),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3093,(R (R Z7000 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R Z541 u79 79),(R Z4560 u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1553,(R (R Z5231 u87 87) u120 120),Z1553,Z1553⟩,⟨(R u46 Z2456 46),(R (R Z6098 u64 64) u128 128),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3489,Z7185,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4766 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),(R Z5403 u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3749,Z7350,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4012 u14 14) u78 78),Z7635,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1132,(R (R Z4863 u14 14) u78 78),Z1132,Z1132⟩,⟨Z2067,Z5671,Z2067,Z2067⟩,⟨(R u121 Z2944 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4291 u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1367,Z5114,Z1367,Z1367⟩,⟨(R u108 Z2294 108),Z5801,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7037,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4624 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1637 96),(R Z5270 u87 87),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2576,Z6178,Z2576,Z2576⟩,⟨Z3568,Z7220,Z3568,Z3568⟩⟩,⟨⟨Z922,(R (R (R Z4783 u14 14) u78 78) u87 87),Z922,Z922⟩,⟨(R u117 Z1900 117),(R Z5449 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),Z6662,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3803,(R (R Z7410 u64 64) u128 128),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4036 u14 14) u78 78) u120 120),Z7688,(R u68 Z169 68)⟩,⟨(R Z1207 u32 32),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2123 121),(R Z5698 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2978 121),Z6923,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4374,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R (R Z5168 u109 109) u120 120),Z1447,Z1447⟩,⟨(R u46 Z2362 46),(R Z5837 u109 109),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3321,Z7092,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z708 15),(R Z4674 u114 114),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u65 Z1698 65),(R (R Z5300 u87 87) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2663,Z6286,Z2663,Z2663⟩,⟨Z3601,Z7263,Z3601,Z3601⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1974 u110 110),(R Z5479 u91 91),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2806,Z6742,Z2806,Z2806⟩,⟨Z3840,Z7486,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,Z7536,(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),(R (R Z4823 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2013,(R Z5538 u120 120),Z2013,Z2013⟩,⟨Z2882,Z6798,Z2882,Z2882⟩⟩,⟨⟨Z225,Z4182,Z7797,Z225⟩,⟨Z1310,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1310,Z1310⟩,⟨(R u108 Z2221 108),Z5745,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z3039 121),Z6969,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4506,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5211 u87 87) u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u15 Z2420 15),Z6030,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3413,(R (R Z7162 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1805,Z5366,Z1805,Z1805⟩,⟨(R Z2716 u114 114),(R (R Z6398 u64 64) u128 128),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3696,Z7299,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3994 u14 14) u78 78),Z7585,Z35⟩,⟨Z1114,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1114,Z1114⟩,⟨Z2035,Z5579,Z2035,Z2035⟩,⟨(R u121 Z2932 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4242 u87 87),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1338,(R Z5091 u91 91),Z1338,Z1338⟩,⟨(R u108 Z2279 108),(R Z5784 u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7008 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z546,(R Z4566 u114 114),Z546,Z546⟩,⟨(R u15 Z1567 15),(R Z5247 u87 87),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6110,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3530,Z7191,Z3530,Z3530⟩⟩,⟨⟨Z882,(R (R (R Z4770 u14 14) u78 78) u87 87),Z882,Z882⟩,⟨(R u68 Z1854 68),Z5409,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),Z6510,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3775,Z7359,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4020 u14 14) u78 78) u109 109),Z7644,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1146,(R (R Z4867 u14 14) u78 78),Z1146,Z1146⟩,⟨(R Z2080 u120 120),(R Z5680 u109 109),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2948 57),Z6906,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4314 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1404,Z5133,Z1404,Z1404⟩,⟨(R u46 Z2304 46),(R (R Z5819 u109 109) u120 120),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R Z3233 u64 64),Z7050,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u108 (R u68 Z592 68) 108),(R (R Z4634 u109 109) u120 120),(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨(R u96 Z1644 96),(R (R Z5277 u87 87) u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2584,Z6221,Z2584,Z2584⟩,⟨Z3577,Z7235,Z3577,Z3577⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z4788 u14 14) u78 78),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u117 Z1913 117),(R (R Z5456 u91 91) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2755 53),(R (R Z6706 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3823,Z7431,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4040 u14 14) u78 78),(R (R Z7717 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R (R Z4883 u14 14) u78 78) u114 114),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨(R u46 Z2154 46),Z5706,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2999,Z6933,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z418 65),(R Z4398 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1471,(R Z5174 u120 120),Z1471,Z1471⟩,⟨Z2403,(R Z5849 u120 120),Z2403,Z2403⟩,⟨Z3337,Z7107,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z712 15),(R Z4682 u114 114),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1726,(R Z5311 u87 87),Z1726,Z1726⟩,⟨Z2668,Z6298,Z2668,Z2668⟩,⟨Z3620,(R (R Z7271 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1982,(R (R Z5485 u91 91) u109 109),Z1982,Z1982⟩,⟨(R u53 Z2810 53),Z6749,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3859,Z7495,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3977 u14 14) u78 78),(R (R Z7545 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u117 Z1069 117),(R (R Z4839 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2021,Z5544,Z2021,Z2021⟩,⟨(R u57 Z2917 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4200 u87 87),Z7806,(R Z254 u14 14)⟩,⟨Z1317,(R (R Z4903 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u108 Z2225 108),Z5759,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3074 u64 64),Z6979,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z493,(R Z4522 u109 109),Z493,Z493⟩,⟨Z1531,(R (R Z5217 u87 87) u91 91),Z1531,Z1531⟩,⟨Z2435,Z6046,Z2435,Z2435⟩,⟨Z3420,Z7174,Z3420,Z3420⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4758 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1815,(R Z5378 u120 120),Z1815,Z1815⟩,⟨(R u53 Z2722 53),Z6425,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3721,Z7308,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4003 u14 14) u78 78),(R (R Z7596 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1120,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1120,Z1120⟩,⟨Z2044,(R Z5657 u114 114),Z2044,Z2044⟩,⟨(R u121 Z2936 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z334,(R Z4250 u87 87),Z334,Z334⟩,⟨Z1347,(R Z5101 u91 91),Z1347,Z1347⟩,⟨(R u108 Z2284 108),(R Z5789 u109 109),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7015 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4586,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1571,(R (R Z5252 u87 87) u114 114),Z1571,Z1571⟩,⟨(R u108 Z2498 108),Z6130,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3539,Z7199,Z3539,Z3539⟩⟩,⟨⟨Z895,(R (R (R Z4775 u14 14) u78 78) u87 87),Z895,Z895⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z5421 u91 91),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R u117 Z2742 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3784,Z7368,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4027 u14 14) u78 78) u114 114),Z7657,(R u68 Z161 68)⟩,⟨Z1154,(R (R Z4871 u14 14) u78 78),Z1154,Z1154⟩,⟨(R u57 Z2086 57),(R Z5687 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),Z6910,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4346 u91 91) u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1420 u32 32),Z5141,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2349 46),(R (R Z5825 u109 109) u114 114),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3255,(R (R Z7067 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4650 u114 114),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5287 u87 87) u109 109),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2635,(R (R Z6230 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3585,Z7245,Z3585,Z3585⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z4792 u14 14) u78 78),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u46 Z1939 46),(R Z5463 u91 91),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2759 53),Z6715,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3829,Z7450,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4044 u14 14) u78 78),Z7738,(R u1 Z180 1)⟩,⟨(R u57 Z1248 57),(R (R Z4887 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2177 108),Z5715,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3003 57),Z6937,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4414,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1479,(R Z5189 u120 120),Z1479,Z1479⟩,⟨(R u15 Z2408 15),Z5962,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3353,Z7125,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z716 15),(R Z4692 u114 114),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1749,(R Z5326 u91 91),Z1749,Z1749⟩,⟨Z2677,Z6326,Z2677,Z2677⟩,⟨Z3642,(R (R Z7277 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4810 u14 14) u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1995,(R Z5492 u91 91),Z1995,Z1995⟩,⟨(R u53 Z2820 53),Z6762,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3864,Z7502,Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29793 ok29793)
