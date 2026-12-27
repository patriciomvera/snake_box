import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s13309 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 139100906021045) (lf 17249042656) (lf 138550545711156)) (node (lf 5435957261) (lf 1062963875027648652) (lf 3211609) (lf 917606)) (node (lf 12684845197) (lf 69825364451415) (lf 1008901983103090734) (lf 87971265249306)) (node (lf 90671650296583557193433100) (lf 7584194661) (lf 125353386180708) (lf 90671650296583557193433100))) (node (node (lf 1351813) (lf 1564846) (lf 3195157) (lf 1032246)) (node (lf 10403111059) (lf 15101206733) (lf 3424613) (lf 7231916387398939181068)) (node (lf 34636696838159) (lf 123710025179297) (lf 954865384644313146) (lf 122056528871456)) (node (lf 11879694504) (lf 7449927727) (lf 15033171998) (lf 11879694504))) (node (node (lf 1187973) (lf 5973286983) (lf 3375405) (lf 123158993305676)) (node (lf 84023517438318590189256710) (lf 52232641372183) (lf 3449251) (lf 114358739402766)) (node (lf 88253503491431971867082756) (lf 107598678076773038304280612) (lf 15033171975) (lf 122057602613296)) (node (lf 93091568025196665124454420) (lf 8389566549) (lf 13690830892) (lf 93091568025196665124454420))) (node (node (lf 13624270987) (lf 13758980291) (lf 3350935) (lf 917590)) (node (lf 14563877015) (lf 12765696389844703002698) (lf 138547525812229) (lf 127553281785876)) (node (lf 11342766245) (lf 892971) (lf 112159246565452) (lf 17181425726)) (node (lf 1531963) (lf 1007675) (lf 116559910174766) (lf 1531963)))) (node (node (node (lf 1138823) (lf 1564735) (lf 3514795) (lf 98964502921268)) (node (lf 9731956877) (lf 14966988943) (lf 3359067) (lf 1032304)) (node (lf 18144022454295) (lf 15101321435) (lf 1135002772669693998) (lf 1153018272367902752)) (node (lf 90673421238057828838834188) (lf 8389501029) (lf 138546921832455) (lf 90673421238057828838834188))) (node (node (lf 188423) (lf 55531042086981) (lf 3162391) (lf 12482953274)) (node (lf 10182836929063844724740) (lf 6107619411) (lf 3457387) (lf 5682272792713718054926)) (node (lf 1318945) (lf 123709622460577) (lf 13690830853) (lf 7674638258362913259556)) (node (lf 3691421747) (lf 62129856913457) (lf 16912449566) (lf 3691421747))) (node (node (lf 1253521) (lf 7047159881) (lf 3375413) (lf 13691240524)) (node (lf 1677910037) (lf 1777753) (lf 3391869) (lf 7674566191972782178324)) (node (lf 1026919682362613892) (lf 129757741613220) (lf 1089648) (lf 1153035866164822072)) (node (lf 103366241058964) (lf 7852433461) (lf 15033172012) (lf 103366241058964))) (node (node (lf 9887797105876965343236) (lf 14698504387) (lf 3375437) (lf 125358956118106)) (node (lf 10404224882845061103626) (lf 104576584825607806998102042) (lf 1089580) (lf 84672461881366)) (node (lf 12416589993) (lf 811083) (lf 116557293076564) (lf 122059079008326)) (node (lf 94905178115550791936065562) (lf 1711436586065690684) (lf 11677974574) (lf 94905178115550791936065562)))) (node (node (node (lf 1597603) (lf 69823216705583) (lf 3227913) (lf 12482723894)) (node (lf 11879587985) (lf 1071978771065159822) (lf 3490139) (lf 119855223881814)) (node (lf 34636831121431) (lf 53332690018337) (lf 98965107114036) (lf 1153022670414479392)) (node (lf 8781505959783715651750) (lf 8389500973) (lf 12080021534) (lf 8781505959783715651750))) (node (node (lf 1237127) (lf 8412670170696942895236) (lf 3490079) (lf 12483084346)) (node (lf 14295670933) (lf 12544308436063486623764) (lf 3457393) (lf 5903651735997144842254)) (node (lf 15100813465) (lf 1153045214564909216) (lf 14227767301) (lf 7674728330355460833316)) (node (lf 3691405347) (lf 13577312605488510795824) (lf 7516897310) (lf 3691405347))) (node (node (lf 1646745) (lf 14564270277) (lf 3277113) (lf 125358553464916)) (node (lf 3825410069) (lf 53332287332425) (lf 3506557) (lf 1153018271562596372)) (node (lf 56628540203047) (lf 62129454243881) (lf 16912523388) (lf 118759872987196)) (node (lf 11437260579116744491030) (lf 1777849) (lf 16912449580) (lf 11437260579116744491030))) (node (node (lf 25840603766799) (lf 12249124497688531386436) (lf 3342673) (lf 14630764634)) (node (lf 14698111115) (lf 14698496154) (lf 9060614188) (lf 7969732112650693017622)) (node (lf 11745452195) (lf 1958125) (lf 125353386082390) (lf 17181573200)) (node (lf 104466222637210) (lf 17181941948) (lf 112162266251316) (lf 104466222637210)))) (node (node (node (lf 303109) (lf 69823216607263) (lf 3244301) (lf 14630469686)) (node (lf 1812111379) (lf 62128917192781) (lf 3490145) (lf 2097251)) (node (lf 17044242358287) (lf 1585320401457315872) (lf 123154362794038) (lf 1153025968949411872)) (node (lf 62125695688745) (lf 1957999) (lf 13690830878) (lf 62125695688745))) (node (node (lf 1187975) (lf 56630687899719) (lf 3277089) (lf 102263038017594)) (node (lf 47832447000599) (lf 14295793812) (lf 3424627) (lf 87970459942926)) (node (lf 11208532131) (lf 811075) (lf 1106006) (lf 1153022671488221232)) (node (lf 64325524332597) (lf 811059) (lf 8456634398) (lf 64325524332597))) (node (node (lf 1812045835) (lf 1663051) (lf 3440955) (lf 14228111444)) (node (lf 5973155865) (lf 15101272277) (lf 3441023) (lf 7969930269934786052116)) (node (lf 7046766629) (lf 15638241449) (lf 1089662) (lf 1153035866567475262)) (node (lf 1405154423445192728) (lf 140753059381432) (lf 119855223881772) (lf 1405154423445192728))) (node (node (lf 1140973581) (lf 1062963875027697860) (lf 3408215) (lf 15033417824)) (node (lf 10805797005) (lf 53332690034719) (lf 11678031918) (lf 114359276273686)) (node (lf 24741897609229) (lf 1958059) (lf 123154362843232) (lf 24741897609229)) (node (lf 68723570860085) (lf 1720444884831944766) (lf 123157382692916) (lf 68723570860085))))) (node (node (node (node (lf 1138821) (lf 16980091067) (lf 3162371) (lf 12080627764)) (node (lf 3288604689) (lf 14966989003) (lf 3277145) (lf 16912449638)) (node (lf 12684894357) (lf 52232909938719) (lf 1026916381612605486) (lf 1153018271965249562)) (node (lf 90673421238059478307651620) (lf 8389533805) (lf 1135032459483644004) (lf 90673421238059478307651620))) (node (node (lf 1613957) (lf 97322144410151951708749891) (lf 3277077) (lf 8456634422)) (node (lf 1220629) (lf 1008921229187940496) (lf 3457381) (lf 1153018271025725452)) (node (lf 52228882882575) (lf 141302345490641) (lf 1026922978682372154) (lf 17181179936)) (node (lf 11879694480) (lf 8523735087) (lf 15301640222) (lf 11879694480))) (node (node (lf 1253509) (lf 7047028805) (lf 3440941) (lf 125358016593996)) (node (lf 83573018345606) (lf 12617996333166656897094) (lf 3187075) (lf 1153040261392826382)) (node (lf 810740302977712260) (lf 107598678076771388835266596) (lf 15301910628) (lf 17181311024)) (node (lf 103916265447589) (lf 8389566517) (lf 14227767340) (lf 103916265447589))) (node (node (lf 1155085) (lf 14698520779) (lf 3547567) (lf 16912449622)) (node (lf 14563942553) (lf 12765696389844703002650) (lf 1089566) (lf 17181081620)) (node (lf 11879653541) (lf 909411) (lf 112159246647372) (lf 1153043563148984382)) (node (lf 94905178124558541550665770) (lf 2072701) (lf 123156980039726) (lf 94905178124558541550665770)))) (node (node (node (lf 1204359) (lf 34638576148511) (lf 3383707) (lf 1008905281033994292)) (node (lf 11879456911) (lf 1071978771065159878) (lf 3391835) (lf 16912466044)) (node (lf 18144022454287) (lf 15034212570) (lf 12080685108) (lf 7674674284960909033504)) (node (lf 90673421238059478307602444) (lf 7315693645) (lf 360478) (lf 90673421238059478307602444))) (node (node (lf 319495) (lf 125907840311491) (lf 3211543) (lf 119859250413626)) (node (lf 10182981044251920580612) (lf 1744981) (lf 3285391) (lf 5903633721598635327502)) (node (lf 1297054836638023696) (lf 141302345441441) (lf 13691297868) (lf 8560081973902582349860)) (node (lf 3959857203) (lf 62129454063665) (lf 1032222) (lf 3959857203))) (node (node (lf 1384593) (lf 13490512069) (lf 3424565) (lf 14227783764)) (node (lf 2214797335) (lf 53332287348821) (lf 3416479) (lf 7969714097152671875092)) (node (lf 30239724216359) (lf 1908841) (lf 917511) (lf 127555697705016)) (node (lf 846777897163456660) (lf 2105577) (lf 15301640236) (lf 846777897163456660))) (node (node (lf 13758505101) (lf 1679437) (lf 3457357) (lf 14630568026)) (node (lf 12550627475) (lf 14899962058) (lf 1105964) (lf 1153006177068728342)) (node (lf 3154485291) (lf 811051) (lf 116557293158484) (lf 17181491270)) (node (lf 94905178124557991190806554) (lf 14020088513050675347516) (lf 12080037940) (lf 94905178124557991190806554)))) (node (node (node (lf 7158066364012550996100) (lf 69823216705567) (lf 3260681) (lf 13690830902)) (node (lf 14027071633) (lf 1071978771065127054) (lf 3539291) (lf 123152819290198)) (node (lf 52229017165847) (lf 53332689952801) (lf 98964502642693) (lf 103364830920736)) (node (lf 8781442908838841073806) (lf 16980484325) (lf 98964502642718) (lf 8781442908838841073806))) (node (node (lf 1368199) (lf 8412670172895966150788) (lf 3178785) (lf 12483166266)) (node (lf 7822230218758660702340) (lf 12544308434414017740820) (lf 3482023) (lf 7010456380421731205134)) (node (lf 15100813457) (lf 1153045214162190496) (lf 14228168788) (lf 1153029267752779812)) (node (lf 1482805) (lf 958547) (lf 8456421406) (lf 1482805))) (node (node (lf 1646761) (lf 15638012101) (lf 3309881) (lf 14227914836)) (node (lf 5972893717) (lf 12691792317210438467608) (lf 3359103) (lf 7674674278363839266836)) (node (lf 88859811084653856798556166) (lf 62129454227529) (lf 16912449543) (lf 122058407919676)) (node (lf 1515577) (lf 17248887001) (lf 1032236) (lf 1515577))) (node (node (lf 25840603750411) (lf 12249124497688531386380) (lf 3424597) (lf 125359358771296)) (node (lf 14698373275) (lf 1826911) (lf 138547525812268) (lf 1153018271696814102)) (node (lf 12550791339) (lf 1941707) (lf 9060614230) (lf 122060286967896)) (node (lf 103366643761306) (lf 16980476092) (lf 116560312827956) (lf 103366643761306)))) (node (node (node (lf 565253) (lf 12819316910) (lf 3260685) (lf 15033172022)) (node (lf 5570207763) (lf 62127843418129) (lf 3514795) (lf 6789122472035066576908)) (node (lf 34636696870935) (lf 1585320401457250336) (lf 12483338298) (lf 114359947362336)) (node (lf 62125695672361) (lf 7584211047) (lf 14227767326) (lf 62125695672361))) (node (node (lf 1253511) (lf 56630687883331) (lf 3195173) (lf 116561923440716)) (node (lf 47830836371475) (lf 118761551593620) (lf 3506547) (lf 1153022669206519822)) (node (lf 1351717) (lf 1876069) (lf 14630821978) (lf 1153029268558086192)) (node (lf 64325255864357) (lf 679987) (lf 12080021548) (lf 64325255864357))) (node (node (lf 2885787659) (lf 6107537483) (lf 3473723) (lf 14630469718)) (node (lf 10268893333) (lf 14564368537) (lf 3473791) (lf 114359142055956)) (node (lf 3825606697) (lf 909421) (lf 1032199) (lf 118760007204926)) (node (lf 1405154423310975000) (lf 1024123) (lf 123153758814252) (lf 1405154423310975000))) (node (node (lf 2214731791) (lf 936861435992506508) (lf 3424599) (lf 15301738596)) (node (lf 12684894363) (lf 69825498701911) (lf 11678048302) (lf 122055857782806)) (node (lf 33538393350181) (lf 1663147) (lf 123154362925152) (lf 33538393350181)) (node (lf 68723570860077) (lf 14093884496544365527102) (lf 125356405981236) (lf 68723570860077))))) (node (node (node (node (lf 1204357) (lf 16980091061) (lf 3260675) (lf 918833288486420532)) (node (lf 5436088337) (lf 14966988999) (lf 3293529) (lf 1032294)) (node (lf 87971266199692) (lf 69825364451359) (lf 95666572148782) (lf 1153022670011826202)) (node (lf 90673421184014633310388236) (lf 7584194637) (lf 138547525812326) (lf 90673421184014633310388236))) (node (node (lf 1105927) (lf 13356277955) (lf 3293461) (lf 112162668904506)) (node (lf 46732801122323) (lf 5839167571) (lf 3506533) (lf 122055186694156)) (node (lf 86441664369572614550798358) (lf 123710025113761) (lf 102263641997370) (lf 7010555471708161441828)) (node (lf 97318457376912) (lf 1958063) (lf 835614) (lf 97318457376912))) (node (node (lf 1384581) (lf 5973352521) (lf 3457325) (lf 13691125836)) (node (lf 10201784454) (lf 12617996333166656897046) (lf 3219847) (lf 122055320911886)) (node (lf 1026913085091496068) (lf 129757943210180) (lf 1089638) (lf 1153043562209460272)) (node (lf 103366442524820) (lf 7852564565) (lf 704556) (lf 103366442524820))) (node (node (lf 42334217707533) (lf 13758980235) (lf 3490115) (lf 1032278)) (node (lf 1269787) (lf 12765696389844702937114) (lf 1105950) (lf 5903651740395191353366)) (node (lf 12416524453) (lf 909387) (lf 1135019265344110668) (lf 122058944790596)) (node (lf 94905178124558541550665754) (lf 1711436586065756268) (lf 11677859886) (lf 94905178124558541550665754)))) (node (node (node (lf 1597575) (lf 69823216705591) (lf 3178761) (lf 1026919679543509044)) (node (lf 11879456909) (lf 999913480043151502) (lf 3440987) (lf 1026932873683042380)) (node (lf 34636831121435) (lf 1843297) (lf 12080701492) (lf 7969822190140798730272)) (node (lf 1433647) (lf 7315693613) (lf 11677319198) (lf 1433647))) (node (node (lf 581639) (lf 125908377247941) (lf 3162395) (lf 123157785346106)) (node (lf 10182981059645284720644) (lf 46734814781461) (lf 3375473) (lf 7010438366023221690382)) (node (lf 10625756950164884619280) (lf 141302345375905) (lf 13690830855) (lf 1153018272636338212)) (node (lf 3557187619) (lf 13577312605488510992464) (lf 981896874993221662) (lf 3557187619))) (node (node (lf 1646737) (lf 14027399367) (lf 3424567) (lf 119860995244116)) (node (lf 3825410071) (lf 53332287348809) (lf 3441021) (lf 87970862596116)) (node (lf 56628003282983) (lf 62129454243941) (lf 1106032) (lf 17181376568)) (node (lf 11437260579666835947542) (lf 2105561) (lf 835628) (lf 11437260579666835947542))) (node (node (lf 918813498284261508) (lf 42336231399437) (lf 3490125) (lf 14630649946)) (node (lf 14698111123) (lf 14899962010) (lf 116557292929068) (lf 7010483406417541988374)) (node (lf 3959791659) (lf 614443) (lf 119855827861590) (lf 118761215164496)) (node (lf 105015911211163) (lf 141304224653501) (lf 102266661453876) (lf 105015911211163)))) (node (node (node (lf 106501) (lf 69823216672815) (lf 3326217) (lf 14227767350)) (node (lf 14027202705) (lf 1071978770662473870) (lf 3318163) (lf 8456634454)) (node (lf 34636831121423) (lf 53332287299617) (lf 98964502642695) (lf 7305766425083811184672)) (node (lf 8781505959233624260750) (lf 15906676941) (lf 442398) (lf 8781505959233624260750))) (node (node (lf 1630343) (lf 8412670172896167501956) (lf 3211553) (lf 138550948364346)) (node (lf 1237015) (lf 14497259716) (lf 3359091) (lf 84671925010446)) (node (lf 123156108083344) (lf 827491) (lf 14227767303) (lf 122056797306916)) (node (lf 33538661834773) (lf 958515) (lf 119854284357662) (lf 33538661834773))) (node (node (lf 7379454317793767374980) (lf 14564335817) (lf 3359035) (lf 14227996756)) (node (lf 3825475609) (lf 12691792317210304249880) (lf 3383707) (lf 101165002326036)) (node (lf 92370185240710) (lf 62129454227497) (lf 16912539772) (lf 17181409340)) (node (lf 31339772813353) (lf 17248755897) (lf 119852807929900) (lf 31339772813353))) (node (node (lf 9961448974183116652550) (lf 12249124496039062568972) (lf 3473749) (lf 15033303136)) (node (lf 981886983751221386) (lf 53332690034775) (lf 810743599498428462) (lf 104463671476246)) (node (lf 12550758563) (lf 1941675) (lf 138547525812310) (lf 17181638744)) (node (lf 1548349) (lf 1720444884832075870) (lf 12080300084) (lf 1548349)))) (node (node (node (lf 1155205) (lf 1564858) (lf 3162383) (lf 917558)) (node (lf 1812127763) (lf 62128917192777) (lf 3375461) (lf 6493992581253686394892)) (node (lf 52228882915351) (lf 1585320401054597152) (lf 12483354682) (lf 118757993938976)) (node (lf 62125695672337) (lf 8523751535) (lf 704542) (lf 62125695672337))) (node (node (lf 1384583) (lf 12027736550504451858438) (lf 3227941) (lf 13690912844)) (node (lf 47832447049751) (lf 52232775721031) (lf 3539315) (lf 104463134605326)) (node (lf 55528357437477) (lf 57731139018789) (lf 14630838362) (lf 1153030368069730352)) (node (lf 33538661720085) (lf 13651140117477859147826) (lf 442412) (lf 33538661720085))) (node (node (lf 9597722763) (lf 6107521035) (lf 3506491) (lf 15033172054)) (node (lf 10805780631) (lf 1008925627771322520) (lf 3506559) (lf 1153035863748902932)) (node (lf 7046832169) (lf 893027) (lf 1106046) (lf 1153040264614051902)) (node (lf 12416622761) (lf 1040507) (lf 98967723868206) (lf 12416622761))) (node (node (lf 2214731789) (lf 1062963875027697804) (lf 3490135) (lf 138553766936676)) (node (lf 10403094669) (lf 53332690001951) (lf 918829990555516974) (lf 17181098006)) (node (lf 33538393350157) (lf 130857723052202) (lf 123153758814215) (lf 33538393350157)) (node (lf 68723570810925) (lf 14093884496544365527102) (lf 12080431156) (lf 68723570810925))))) (node (node (node (node (lf 1335429) (lf 138551150198964) (lf 3416479) (lf 954862085505450036)) (node (lf 5436219409) (lf 16040845521) (lf 3342681) (lf 16912449648)) (node (lf 103364831641740) (lf 69825364418591) (lf 95666572230702) (lf 1153025968546758682)) (node (lf 90673421238059478307651596) (lf 7584194605) (lf 138547525812336) (lf 90673421238059478307651596))) (node (node (lf 122887) (lf 1613893) (lf 3326229) (lf 116560715481146)) (node (lf 46732801155093) (lf 6107603027) (lf 3359083) (lf 17181016076)) (node (lf 86441664369572064459407374) (lf 141302345441489) (lf 102263037575175) (lf 7231916400593078714404)) (node (lf 11879645328) (lf 62129856913489) (lf 917534) (lf 11879645328))) (node (node (lf 1646725) (lf 7047094345) (lf 3457327) (lf 138552156323916)) (node (lf 10134634630) (lf 12617996332616565440534) (lf 3375485) (lf 17181032462)) (node (lf 1026919682161262724) (lf 129757943210148) (lf 1106022) (lf 1153049059767681072)) (node (lf 101167217803412) (lf 7852564533) (lf 14630469676) (lf 101167217803412))) (node (node (lf 9887652990688889487364) (lf 1794251) (lf 3162439) (lf 123159932829786)) (node (lf 50031738740763) (lf 12765696388194831515674) (lf 95666571690028) (lf 7010456384819777716246)) (node (lf 15637749925) (lf 909355) (lf 116557292945492) (lf 114362497499206)) (node (lf 94905178124558541550600218) (lf 14020088513050675347516) (lf 138550143057966) (lf 94905178124558541550600218)))) (node (node (node (lf 1335435) (lf 34638576082975) (lf 3211529) (lf 98964503134260)) (node (lf 14026940557) (lf 1071971074081079438) (lf 3473755) (lf 119854284357718)) (node (lf 18144022421519) (lf 53332690018385) (lf 918833289090400308) (lf 101165807632416)) (node (lf 91277957943850287122169894) (lf 8389501005) (lf 837768490630152222) (lf 91277957943850287122169894))) (node (node (lf 1171591) (lf 8412634141899923931268) (lf 3277083) (lf 125356808634426)) (node (lf 14295441557) (lf 12544308436063486623812) (lf 3408241) (lf 82472901722126)) (node (lf 1297089471455625232) (lf 1013431976446263456) (lf 13691314252) (lf 104464611000356)) (node (lf 3959873587) (lf 13577312605488510992432) (lf 119852807929886) (lf 3959873587))) (node (node (lf 1384601) (lf 14564270279) (lf 3227961) (lf 123159530176596)) (node (lf 2214797333) (lf 53332287348761) (lf 3473789) (lf 1153009475469443092)) (node (lf 56628003266595) (lf 62129454243913) (lf 16912449541) (lf 104466221613116)) (node (lf 11437260579666835849238) (lf 1908953) (lf 917548) (lf 11437260579666835849238))) (node (node (lf 1171471) (lf 44535388872717) (lf 3260753) (lf 138553095848026)) (node (lf 12550627467) (lf 122060489179290) (lf 125353386082348) (lf 87970996813846)) (node (lf 3959808043) (lf 109412288176133264657432618) (lf 123154362794070) (lf 122059750096976)) (node (lf 104466222637226) (lf 17181941996) (lf 8412553066105004310580) (lf 104466222637226)))) (node (node (node (lf 172037) (lf 69823216672799) (lf 3195149) (lf 704566)) (node (lf 1543675923) (lf 1712209) (lf 3375457) (lf 119855224062042)) (node (lf 52229017165839) (lf 1585320401457315920) (lf 1089590) (lf 104464342564896)) (node (lf 62125695688749) (lf 16980484301) (lf 12482723870) (lf 62125695688749))) (node (node (lf 79791760605869320014184452) (lf 1630279) (lf 3244321) (lf 12483280954)) (node (lf 47830836387863) (lf 14497259668) (lf 3391859) (lf 7010483402019495477262)) (node (lf 2885984291) (lf 843875) (lf 14228185172) (lf 114360350015526)) (node (lf 29140480991253) (lf 811091) (lf 119855223881758) (lf 29140480991253))) (node (node (lf 1006739467) (lf 15638077641) (lf 3391803) (lf 138552693194836)) (node (lf 5972959257) (lf 123709622493385) (lf 3408255) (lf 1153022669609173012)) (node (lf 1384489) (lf 15638241481) (lf 1032197) (lf 114361960628286)) (node (lf 31339772813337) (lf 15638143161) (lf 8456421420) (lf 31339772813337))) (node (node (lf 783705509597364358) (lf 12249124497688531337228) (lf 3490133) (lf 138553498501216)) (node (lf 10805797013) (lf 69825498701915) (lf 837765197262700590) (lf 1153025968278323222)) (node (lf 26941055131661) (lf 1958091) (lf 8456421383) (lf 17181687902)) (node (lf 33539064504365) (lf 1720444884832075838) (lf 119858847760436) (lf 33539064504365)))) (node (node (node (lf 1220741) (lf 12819316910) (lf 3178773) (lf 16912449590)) (node (lf 10134659219) (lf 12396716473473078722576) (lf 3391845) (lf 7010555458514021908492)) (node (lf 34636696870927) (lf 123710025179345) (lf 918836587625283642) (lf 1153040262600785952)) (node (lf 97318457376912) (lf 8523735143) (lf 14630469662) (lf 97318457376912))) (node (node (lf 1646727) (lf 109964519030918) (lf 3162407) (lf 119860458373196)) (node (lf 84022336846697872777953286) (lf 48934106488855) (lf 3252619) (lf 1153025967741452302)) (node (lf 55528894341157) (lf 107598678076773038304280644) (lf 15033475168) (lf 1153035865627951152)) (node (lf 93091568025198314593337380) (lf 8389566565) (lf 12482723884) (lf 93091568025198314593337380))) (node (node (lf 11476787339) (lf 1679563) (lf 3522875) (lf 15301640278)) (node (lf 12416393367) (lf 1794139) (lf 3539327) (lf 1153040261795479572)) (node (lf 7046897705) (lf 893003) (lf 112159246434380) (lf 122058542137406)) (node (lf 12416622745) (lf 1007707) (lf 102266258800686) (lf 12416622745))) (node (node (lf 3288473613) (lf 1062962225558880396) (lf 3178841) (lf 15301853284)) (node (lf 12684845205) (lf 69825498701855) (lf 954858787574546478) (lf 7010483408616565243930)) (node (lf 33538124849165) (lf 1941613) (lf 125353386098788) (lf 33538124849165)) (node (lf 12685107381) (lf 17249050849) (lf 12080513076) (lf 12685107381))))))
set_option maxRecDepth 524288 in
private def p13309 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x135c20383e490130e241df83e488170a9c205477d84c60baa1afc77d05c20d7c1b283e50f5e0fd2205c3c1093e1df417084d70815126624c82c4900f1de420582e0900b1ebc1f3480388ee1342261c4c309a1200611482af04e21ffe23584748ffb11f420a47fb82121bda3fcc22f05691fde13282e08feb0f043bd405f80be0a3a3f9c393068912ce11484b28fe307fc0f947ef83560792258c38b096112ce25984a08fdb135c13284a08fd71ea41f347e987220f9a3f3c22d0569127e1328407093d1f4e150825f0f7f0e543df47cf85d60dcc1f747cd8542097c14547c984b608f23dcc1410f330abc23b84a48ef70e3c1f244d5872a08b41a244cb87260fba261c409062d13061cb83ee897b0aa425dc25b05c112d60b1814889670abc238848c896308a40a044ab82de07aa161c47b058501c603884aa851b0ddc146423f844a08fa255c0870809128612d877a84ef0e3413b405f805e017a24fc3db0f99126e1c187b8891708343cc440387ba100a1d0c3dd0741030601480c0867f0f843e7423d87be1f22046c08d034d050619a833e8153005c05440bf80320502033c01500cd01a600a806880eb00a405f4027804e01d20a9c02b02a502b600b80ac8157005c055402d805a08f2243c4cb093d103e26a840e800312ac000441b8956106a237c4ab08dd088e24d822288fb126c23e4477893611da236c49b08d910c624d843086df12cc1b74473896612c2225c4c1089511c6260847288cb1304250446188c2121a231c46108e1021e2618086887f130c21f43bd897a0ef220ac4bb0779103e25a83bc844711941114037882a00da206c40f006d1016206803680031014000445f88be118c26f83fa83cf0c1410980e703ca0eec1ee81e706da0d9c1fd84d70996122c17441e387c2078a0f5c3e103d507961f081e483d30f840f443e587b60f921f4c3db07d10ba61ef82e885c30f7c17042e387be0b8a173c3df05cd0d0619a834086870cd41a1416180621f4a063c031018d04e60b08138847f00d411f40c58062031203bc02f00ed01b600e806c8167007c05940c38062030a0a1c021028505260108148828f00840a3422f804608ba119c023046508c60118230846b008c11a478387b61e0a201c219060e0e82043c4030001018604180870e15017e03b805f00c20df21fec38d027e060a1d0c3a107f91c0638086ef02321ae222ac3db08a91f963bc849c89a70f6c26941d981a207623f0c01f00461f821f5c3bf07120f6c1f547e3877e0e241f3c3db07cd111625984448fc30b6415d47df83fe1e9e00f80210391134e1f387a709a51e9618083f488ab1e9422a47dd84fe14aa3edc4a10982110a3d0c7a10779067e0208045033d1eae3d58270894712cc25147d98b2e12fe10b8610882312fc20880368b1b163410885968faf128426084cc8853130c21444b7899612dc1de44c5898a16fc0fc85ba898b07ec0fe85ec8827104c01b4421898a1082060c09701811f5633c8667060219723e9c0e101851136260844c8fa30f1c25cc4c109720ef220ec4c30839105e26284168827104c05584ab0845115e16a803708ae120a21ec4bf08791f3e0b681fb03cd033606680d905891f363bd83c106be0f92249c45f08c6124a23dc4c108f51eb6231845e88d30f8410687ac84ef0cd424e8469068605fc13b44d389a61eca3e5c79b098d1f2615482f505c10b961f080e705f20b9234fc17f0d3d1f1e1cf83f483a302f40e847c5817a1bd23e1c25f04f1113e22781f2885b130c21644398872125622b8036889f0dec1784437886e12fc2274485890a114e24a845289530aa416243b3873a0eca1b7c4a906dd132607982ec880f101c26447b787be096c1c787b68f7f08b413c43b387660fd224cc7bf08f5122626a848888170d941fa43fb87ba0fea1d9c3db09a6135c2058407098e122c1d9440988121262228c03708a2076a1d9c2e505c60d7c1d983e4818f028406347c1873a0fd20d1c2cb058906860d1804b03410fde1d183dd042a0fda3dfc4c109b11ef61ee83e50f5e0f741cf83f6894f102c253836e8923102424842658996122a130c26504c2004a3cac3f50f2a122a235c4b308d51eee3bc84ac8f73096c1ee87b789ae101c24584d30816131c1f283b305c11ed61ce87b387ba0fda3d8c393068d1ebe3d384d28f5b06bc0f143f587ba0fd23d5c48909aa11a23d4c4890f4f135426344478966111a0ecc1d9006e114622884578956104a0a2c421098a10d209cc139028910ee0fd845682ab131421d400780660554003805488cf130c23347a588160fae26383ea8f470f7410b83fc86bb0f041ee82a506ba0fac263840b08aa12d40f1836b07790d761ae8361077a078c3d0c4b909821162198c2d906611e7e184878885bb012416e479d854a0b2c161479b89aa11523ccc3dd035e07ac3c383f68f2f1e2c18b4795880e135a3c9c3dd04220e8c0b783fb0f0e079a3c0c335078e0e343c0479185960c5a3c7c26305e11e361cb83f28f171de424b478984ce0baa3c1c3c3072207f41f3477f84c609fa1fcc3dd07f1115e1ee87830816131c3bf8457080e135c1fc477f83ca0ed43bf478789ae1e1626584568f070f7426983f88f0304fc1a1477f83ce0d841f3477d87ba1224245840b080e131c26b83e506b60fd23bdc3df054e0b823bcc4d509a5) (ReplayFast.packedGroup 6 0xaca452c2cb055d094e114825310491e861ee81af0f4211a23d5c3810452096c25082990f55228e1ce83fa858b0a9416583e1035e02f416244bd860612f2450c4b10fae0f9a44fc383109909d63d487f482f305e413a489d85321e5a44dc4a110ae209243ec39d060e0fd215dc2ed05d603fc43e40918122069a057c0af057522661ce87f6912f0bec3e0486382e2218a44ac3fb093e135a449c30b05152246258822904a50006000842f01d1223e0798866901b05cc406488d844e028c15c436f84b60dba445c20504f5079e10981e682870e540a14825878a2092258c3c5096120de1c688369113080c079887d05e101f6041807c910f08141f847ff8ffe09d2442c26504790bbe1c982ee91070e6c1d6488188b207a23f9c22706961fca43fc2eb10fb0dcc1f9487b84ce0bc2112c225045d0ba63c2826505d121e614c8385076120ce1ce83ac85d320cc1744877845e0ae23f6c3e102da0e1c1b7479b810610e2128c25105710ee63f683fa83cf079c3c383b886f71eb426f845d09220aa418083fb06ca0ba20c9c37b03250b7617b84ba845705b41154261835e083416e83e70f3621da115c39d0825004e1ca8261002608ac13c487785ba134a3cdc4c706ce1e6c2344875835e07aa1f2c38307c921ce0b68412866f0e7419b4871873a1e92170c3df07ea136417084d6887f06ac0b6813f03d210fc0e0484b84260d6a0b7c211074605bc425486f8f36127219fc1fb067e1fa2161c2c309b11f2e0fd87e8867f1f2c19f47958f2a128242cc0e7060a20c417142e189720994170433987ba0ce21dec30108150dae079885c86730ce41de84b90f5a136442c433986d60ce2436c30508151c5e101878c8927124c413433d8d7a1bd4087871685df008c010834884470a9c111429b84c609f20c0c2490301073e152881c8363099c177415383fe113a015c1cd039e06c4015833d02a501f614d807d07620d94139486b813202a2434c01700360aca433c26706120bba1acc3c5070a0d64258486584520f1419a825b070a128c235836f09620e9c138425384a620fa0a1c0110456050a431c3a504ce0df2430c397013d0c96192881690bf0a2c0c5c2810496062a42dc2a10879048e35c86ef02461c820f9c3c5045207cc40bc2a704b60b9a1acc359075d0dde207849c83e7215c1a141f186e20ddc13c419583e607c209cc139032206540b1808a86f30a5c140405f86f20dec02f480b854e0b9a04ac095034d022e04581a682870d240b381428fef1e9415483010fee135a1a0c4a308e60d040bd83ae896706bc07382a90f42205a257c26901da0bb2134c26905d50ee618283f886c70f9c3d7883486b706ac0fb84ae828b03640a2433787060cda055c0cf01550a4e065829286730d8c1dc4223878a12ca0f7c1af06b5036e19c8222813f08141f94089840207ba03cc0db013d009e03c802680bb022402e448587fe1302118c24b046104e601081388827083442d846886b705b410681e2866f202c3d94325892607a216ec35b06c2212a16ac3a5051d0b0619b839b094d09ee1c983f283df07bc1ba83f2831709ec13e83950461060624a848305a5058619281348257093c02a407580ea04aa061c435025d027e04f80c280af0b0402b4005800a002c02a40038006002402a414585aa12140ed412d802e104a02ec3a500b904760c08361031502860508160809b013416e40578192025c08e8056815704b40a280aa8fb31f6431b8621041616aa3ecc7d90f7308341098594886718b4106861a8853084c2c840778112017602e807680eb10cc2148074887f1e6c2244405871608a43dc434585ea0aa4171424d849a0a5219ec43f080903c61e3833d037d03b607880ed002508c6112823082eb05d40f741678692059c1a2485d84c60bba0a0c2290281207e40f84bc900b20141fa40df8352103a062c0df0189216e3d684df0f6521663d9836703c5215e251848e82830504138825388da129211ac253046921561ce838505320eb2257c16d03c5121e15087c286b3121c25740e381c6024e049813486af0e5413c827f068a023c1ac835700a9214e1a6814090a30f0c0fc83e68f771eec1fa484f81e61e3a426c3c107c90a06140837304f51e2e00a808108090a4e03e80150052025c209428d851a0a4a229c37106ee09f221ec25f04f910ae044878a884b109422981da818310f420c806680af030421584210155009e02b802687730ee4425c7b310931e1c0f14847898a18042e881f70c691e2e02e806c847f092c11f46b78f160c6a158c2a50561037606e80c48233046435b484583522072421c173104121060ac84948fd30f043f448258716209241fc25b04e920f605080c2907702f40e64839842618ca418c49109ba20c241bc13f078e0d0241ac21707f120ce1b681ea9063084c1fc482f843220b61d183fa9057039c0f44829827e06fa413c2a705c520961148342904707fc0f98368904307fc0f7436983fe07c20e8c0b1038905460a881d085c30da4170481f871e1faa40ec337097118e610586389037039c0f5836d05c91ff60428439887204aa162c7fd0589206605e81a3854a068a40bc1af03c9038607080c4902b0d2c1a3481381620ada024c049054520461e0877b0f521282227c0f3089d203e0b681f703d120361d2837c83e707cc0b982209017)) (q (ReplayFast.packedGroup 6 0xb1203ec38500f901d604e807482f30d840bc41a5843222820cfc3c5056506161c5889082df0e2c12940cb83ee032a064c38b03e5025e064809682a30f84259414f87020d0202fc37500bd032e1e3843e81530f7c4324097812e02a204cc5a90b2e07ec2c5407b880e1e140d5885106c2078a012c02f006a0a3417982010aba0c2c13382d509ca00942bd85070ae61a0410c83a109b2135c238844d0f0a101c03d85871112027c292851106b613c203dc21900f60ed40a8861c80f70f8c0d2877b0ac609e43df8227114a15aa012c02f006a08042ae828d0616099c16a828f07321394012854705e61f1c26d84a309ae101c03d878505e20394079851d042615541f9809f03ea07943c981ab09e901ee44f877b0a5e0e0c13c822710a601ec27680cb0a4203cc178407b80f61e3c07984ef0196148a012c55d006a00bc146830b09ca099c16a820105e60ed401285790a0a1f0426b84dd080e102404c858507e607d40b788890c61026644f83bf030a15a42bf807b0ac100961da855d006a00bc146830b09ca099c16a80250ade1404201821909b211340a88518804b157401a802f051a139417987c109ba10240128099030a157a04cc035005e0a34179855d0f82135c203830b029e15d444f83bf0ace01ec2b84025806a00bc14682f30aba0c2c272826705aa080404c87c109ba10241da80250786061427e850f05e2054c07283670a3d061614c819e804b1f0426b8785004a1424444809f09ee13d442584e6804b0ed401283f3111207d40b7851c804b159427082990049026601a802f051a0bcc2ae87c109b611cc222830b09ca099c147839905aa080413e8063029e026428484f3070e05ac0cb8185075e04ec1a5834d068e160a04cc2f30f82135c203889f077e0bc41da82f301ca03cc10d87bf01320d9c27f421b876a140c1b38522829f00d4017828d0616099c100827d0f1a04041784009801204120a6c6fd0d8e043c39140bb82161aba05bc83105c901ce0fa81e680e3080c13d4025806a00cc012802f00621be439b87670d8202dc05d814f029a08e411d807300e1002601c800900d908061b88373051d06962c388090b01067e01780310df21b04087831a8133098c3df878f01e6148203dc2630f7d017615087cd051a017422940478942215c2584045913e1ebc44b404380f60262020c38702d6065c0c1402380322102010c3c10fd6202a00fc3c307c900761e38828800f15641a484e30692007c0118549000e010402281a507460f7400e802109d205ac0cb80430402146c28b821b10e61a7c39240438a7e0bbc2a18549000e010402281a50042011c285813f0e5a010c3c6852b05460a64394404383ea0fb40cf402385de150c2a48007008201140d280430046011c3f0848507fe0ba429582290e76065c274437987fe0fc20cfc2ef000e00740108023033e142c2a1838d027e22dc34e872704b209b43ee401f8aa213a42a48349032e145c00f854907060e7400e802307ee0de426d401f8692007c271c21909c5007e295801f0086010402280470a8a135c20387f505d115163da85488a770a643b844d383f6134a27cc2fb07e90d2600384f8850306a4376424b8f5e0f920c8c2290fad05ee26d84731065001e00381910ab213a428b824b02f6154413087de82f713a4003819100820074011804505de150c14088610a561cc4114817f02f6069c3504281800e145c100851b0ab213a4439839d0a91092e1e283c10a860bbc2a840078322156402180410042008c02280470a160f24140854305de0d242a88549034e0dc41ba854504960824003428189d204fc29d85510e620e5c1404731832201040108023008e14ac114873307fe14fc15187310a9114ee274813f066a06442ac81fd0fc6133c26684c70946112c3c0851707920f740d4840f055a0702140c13f0ab21dfc242853b0a7e0bdc00e802100460a0413f82830e690de6239837907611f5e3c187d70f0122e60b687a08fbf1f7c28d4191803e064240fc39d070620123bfc397003a008c3bf47d18602207a3d3c25b0fed03c607887808ddb0cd43e8401f8046007c15c41198dfe0464376473185321cc2100c2010f4d06460238043008a01041744007800e064245bc335094e11041fe4405878a1012458c3ff07dd1ef6114878084970e0c3de422584960892457c5e91143084c2ef40cb872222ba03ac109019601d20a0c38b028107ae0d781ea81570a8421540998132042c05540c3815a10840614389878a0e22437c83710de0d6a417c8b10c6d0e261c488a0898b131434545338652038a234c1ab081d0a2e3918775062a1dc2127c24f04aa0a2a1bdc6330b4e0dec17e866086f7223c33a4367842620bc3c384aa85d314cc29b8054825700d409541bf89ae1e1426c844b09b61114251838d02da06ac0fb83c7027e20dc2348183037e22ac0e08343048605740ec41eb86020aa41bd82e903d6135c1b383fa90930c1c1fd47b3876a0f9a19cc2a50671115622a81e8886f10dc09744d389a61ecc1da8848916b08343da48b387060f9a40ac3ed102a0eba1afc2a906020d7a458c1fb0ba522be10981fb09a522b610b86189157062403f8182900f122440348a981ca208a421c2090432210c2f048a78f5e0fea158c2cb056109860fd826082f30db40bc48a5854a2292159c2a70452) (q (ReplayFast.packedGroup 6 0x82408880b50051076610e802905121d5a08ac1150e390696301867f0c6e032c2e94115822a08743ad41158412084c08d81110c5e17b42df8139027e1bc2087c1a5089e043c31686790cee19d42d08213073a0e0c24c85c8821f06942278401038e0a2c14482f30eaa1c8c363884701320454085881303b2043c31b85d3067e1962087c68b0cc61a1c32b88970596136438f86c308f6043c0d141db89ae1e1420381e28187077c06141d981320874002876083a31d4438983110ea507260e881c906220c4c3b641d18e3a1c84187871a83931dbc18a8772838f1c8c3ba83110eed070e08482ec834b10043aa81a50cba199c33c86770b920ef40fe864f102617e20d2c7230eea0c44185877683431e0444681c0831b0e440b68454809f00bc0274169842618d20b2c807092d058e31982110bc9057e21986788247164c214858e8227048c08986fb021e1b12099c39d03e504c610681ea82330ffc198411784260462089c113022e1aba090c0a109c9046e45781a5041e18da08cc39f03c9042643d830a820f1dbc352826f0ec904163c6842a81eb162c2d185970196164200bc01703b1038e3dd83b08043096c01040d584be0b52068c5c903fa17e2067c0cf0e0e044437540cf821a1fea05dc255054502d614486f88143028405a80bb0e0102b637781210d7102ae0fc8096814302d4374409784d21df443b4005842612fa001c005000502560fe85c0811b17ac0fe85bc8117033c21c4057878622ca011c02300ad0186025814880af046408486b102421b92027c0350519010e2fe834d0bf5009e0af811e8047042408d811502221aa2003c8130086008c01380910e860f540e88023004e0244058804301f6013c0988133000e204a027c023004e024403040279026008c0588043009e0cac013404f809e012c09a8022800f0aac195832105ae001c02a803100ad018602180610e85009e07187428047010c013874310260b64011806101a9009e01180b101c5008e40980d10162010c155808d020e04140558027015a0254050808b0da206cc39f87090de602140118096812b02543a140ad816203d2013c0b1011a010c0b1874303421c8c371818d03660aac06780ad083e107435380270d8d058e05580b1011a03d60308106805300a435781110d7900a608a810f0de9000e00180f48047108c067873f0e8e1a8c379824700520a4c011815f0e5a070c39c408d8086204c0558163011a1d0a0b1c06107aa07420a2c597041a16aa071c16302d2071a06ac0b101aa0742068c3cf1025015e39e86d10e061bcc02b87448087034402183d71025034615581b30162038c3a680d10dc504be27d819709d503460ad80d081c7010c1e9881281ab05940e4404380860f4440940c383ba0152055c2d9102501fe2e481970bc5010e06a874d00860744030c2050801010e06a84250756010c3a483ad016210941d580d50da60c340d982ab0e16018406140438162010c19482b680870c3406a80b103660aac021807f01561c4436b80c3819e030a055c0d5008601fc058830d03660aac19380aa80ff020c03f869a81571b5405580cf01a61c32055c0ad084210d4097870e8087074418680b10556040407187110dae1c1402180ab0d75038e0588327056d035615580d5036610940ae80d081ab02c421283ab0db603540a280e31025035606a80b10d99051606a8425075602c40d982ab061a05140ed86cb0dbe0cb436c414582ba09240a241db83b60ca419586dc83b71b2419386ce823f092422840d5884a05740d982ab01aa047c21281d103b6081405884010dc5076e04181b3061a076a212c74b02b606cc15580d1084912ce04782a2884b02c437043ad8656204a068c0d1023f1094056411b8dce1bfc08786b28213042408f810d02361aaa084c1190216042435641e383f605b41c887b303c502de12d80b6870b0e14239846b04e21fcc1d641eb81ce07aa171c2a906060b8a257c8270f521fa224cc16d09a5104e0b681fb0825124e2ce85ab0602167a21fc33503560f841bb8342886f04fc1fe87db1049100e165889705f61e5a1fdc2cb112e0bec44e43f7874a224a1f2c301094102d605a87010212043c35a43e387c60bdc17d85d487c7176417a85d687b3074c3ea43a3892e0c62170c1a905c10e86109835b073f1e1c451436f85f2039c249882a86cf05b443a429586e60dc4017803505290d861e283c90c1903c60fb80f083b7057c06a843703b50d5e1ce87a683a7074c1a5c2ff05fa0be434841d383a616dc17a85b283a70bec17b85ae81e306ac437835b0696116c22c83d90946112c0e980f086930a6435b434785fe228a06ec0dd0ded0d0e1a6883686830a9c12d8229104a226c18d84a5061e11b4138431b84521e644124051879206ac19c404980a20122177c3850532220a174c24b112d0b9617d82c58ef21f02128c1ab0dd907e612882b680f707e403d42b387fe132a147c2f707f109f6108882c84f30bdc26e83f8837b0e7c1fd41b5866a06f40da8377068504ae1ef836e8037005400d825b070a1ffc095425383ea0de211dc307017a126411d419383260b5211dc3070f45006600c801b078e0d0a095c2a710d1001e003812a8027001c0094239800e12ba076c00701d9086e003835680ab001c02a4201866a0f1c0d484b683e7229c459409d85fa) (ReplayFast.packedGroup 6 0xa9c114819f01a60aba086c38b0c0e08a412d85130a2a128402382231136123c2468159049211ac2388271107e067c04080d3081a055405f80a98152183a05fc13702f202fa076c607021a181419d8361032603b4307410d8c0e182c165860882170a9c0b681ab03d2117424882e681db182c14c86048187195406180710ca103861ce803903a5030e32c864d01860384071c34d0ca5038617b838101c20b1425640e1873a21541d7863b072e170c0cb825f101a1782067c25f1019030e027864e8167212c109845e81430394094810b019e043435f80e1051206fa02ac213068d00fe08d858d0b5500f60788648807721641dd8213103500e612d82990709000e00181248067000c06140138006004a018c003047100be00180ec8053000c02a402584c60df2006c39d01c5002e17d88970349002617b8165062d000e29c802f004a0a84019800d000600ec0058031005202cc004802f004a0cb40d340318062157400685550a6e0ef429e4033805e0094191831f006500c6017800310cd0036006855d0aaa153429c8383073a04bc003850d035e201418384e4801b00bc16c83ff001900be0018025007600bc0188093024100d63cb83f480530a5404f400389ca00d4012803b007205840178031000603cc10e8028800700d40018025005e00c4191814c800700f401c8031007600bc01f8003004a0a1c141814d06fa02841cb8400806b00bc01884e5022613942ae8025007600e42998135065a00d43bb83050f3e15b201ac03500620c1c37d8769057e1dca0d7c1fd09d5069e14a83ee801b003401f81d083270e2c0d74033806a00c40424025804a00cc2a6412f87820f0c29b80070a1900ce01c8035006600bc01e81a70e86064c097404f84060de2012c025009e151c2ae83ff0a9a155417987c709ae101c184853d093e14dc003850d0f0613aa105c4c307d1073e404867a81ef0f240e7402b805603dc15b41ed85fa1e420d7c2a704b62002082c1af0209074e17b84db0f8106fe0e98718828b18b40f3867880430e3c01040a1807200fc15180248007028401481ed0005043e0a28217041503c631e86130c8a0e74087863b0b8203c4321807104f618940fa887281e3191400385f10b8214a429683dd01e2190417d87c109b206fc14086250552222431f40f18c8a001c2f885c106f20ffc16c82030c4a0834078410f8c260a94146864106f20acc0fa82030c8617040878624851b0a943098645073a0b2c11d859880eb0b2c03a418785ee061a13ec16d035607dc1b740758922102423e834506320c5c03a84a8812f0aec04b422584fa08942dc428b8f4a0c0415482c2846304ec40a405f85420dd442d848700d608c402f426f892609541458670844b09bc112428b860e196a13ec26f0b620c1c18085b48417082c31b426f860a0c1c3474255860a0c0c33240c580f203140e24251873a2252126c0bd0c3d091e3d788a2844b1a5c18186948437085c3da421587860efc2fd416b860a05aa108c3050765083e10b861e83e7084c31340b7878e02da0f5c2fd103106d61e381b483c70f1c21f41df878a0d020a8c20b02a107761c8849883b30f1418d4193874a064a0e9c759062a1d720e8c4c109961fe20e4c13f071a06220d2c7c70d01061e40383a282ff0bec1a4889682fb05f4345416b89361f02031c06302d505f62f382150c3d05ae1c3819702d6061a0bdc1af097101fe03f8674824b08b410d410584fa1e1c082410f866a0f1445c40ad8b1616a40fe8590805300a4056833c810b1dd437e82bf0ed501d60428074820b084425540f5872e0a6a065c0f5019503660bd88a28197187431c85b88147085c30e402781b2009a015c10f0056028c08286670cf21f5432783f3072e19d40658640820b043c01580a304f6197433386790ce619d41ef82a9073a1e9426b88130c3608042fc40cb873a1e52051c44f0056043c13d80a30cba18b433c86750ce6193c15280cb02be1ed2065c3c5066a0f8426c84b9035e186a05bc33507c206ac1bb8780814709ec1f9837305e2039415b80a3102618b433985f901961722015c10f0056074c18580b70cca041432c82cb0ee5041608285d2816f0c2c0e9827b016e049432d865f0c960fcc1cb86610f5618f2092c78d03a60c2c05b87730596193431d83570ca902de05b81050b8902de3c680b7020b204c0e8827b03920414352817d02fe1d0425a8734820b0fcc3c6837306e2041412684b28057113c015411f85ca127208ac3e104a104461658222816f171c2e083570b9d02d61fd85fe8057043c13d83f3072e00ac18581d3016a1a2433f86710c6e19242e987ab0cb21d4c0fb80070c0502d60e980b50cb618a42ce80b70c7902d618581d30222135c13280b50b3e1f242cc40b5816a074c109821d0ebd02d631587c90c4900ae01586290cca19842ce82ff0426228c26b8785038603942e283670c2d00ae05a810f04f60fcc1bf8397022a0b3c16682cb0c4e14d431d859b0a62195432c86510b86084c1ce8897053206fc26d84d908e6113442a83b1069a0d540ce8197023e185405e802a822b08743ec875a82231f041fc80f58c66084c2d340b5821e09ec1f981c30f1a0adc03c837305d60bcc15b80a3056a03941ba8371102603d40d28115016a001411283f909ba10c409282bf043a1c5205ac31503b2)))) (q (q (ReplayFast.packedGroup 6 0x137c04dc1bd0d0100760d9801f0b9e152c344867b066a0f1c1c6813f01b6028c3198839035607dc0b6884b10de116c22c80170946111422587a10f020ff4455801d0382026c156824302ba075c09640a3803e080c0ba814701461cba06dc001043a034e444830a802f04fc1c683c702da07dc0d5845b08b2128c222844b0f020ff4455801d0382090c0ad8016819308340f7878707f100b601682fd05fe199203cc13f08ca112c0d0404f80020512011c68501ee1992000c00107fe0b6415b80c90666013c1f880ff023201e4144801f043a008a064c3ff02060fc2000c2b3090a034c06480db01e2000206dc0c901a60b7c159801501b6030c313825301d3079c00f40db8566034c06480db0bf60de402785cb03ea18bc0b681ab064a039c00f40db81a60acc0648015009e034c064801f078a0cd415383df060a128444d848d092211c426e8415000a067c0de81b70bf9005600a867e81a7034c2cf80d30566013c1ff8887090a19c433485f70c56171c336863f0153212c054845a81a70c241ff87ce804b0e5c01240c987fe221a060c38703ea11142398231030501b60368106817f119441b40b7815a19b2057c0070bd902b600385f681531114251833502da07dc3c0883707fa07241d4826d0fd9029e03a84dc814b1e0c2e54099849a198a019c033038902464448666803f169c048808f0b3e007c26387790b560e743d2859c803f007c2d440918b1602443c6871703ea165c2d5822b0b2902462c58021000e1644047859f0b3a0aa404885a10566013c2d1859703c61692048c59d011e167c2cc87c90922137444b85aa811f024404788890b2d023e010879f0b42169c2d5859d112e135c3c2826705e2039404781ab014d02462ce85a70f3e16842d585a9112e135c203801f8042007c047c0070b2100862cd80910b5200842d3889f098e1de42d588970b3900862cd80910b520f0401085970b56162c13085948043023c01081530b3d023e2d0808f0122211c2c885970b5602641068594813306ac2cd80910b520d742ce408f8042223c2cf40218122008404c80a4804302a4047859904b602442d4859b004202bc40580e5104602b2057c59b011e166404882750b51008601080e5032902a60fa80a58b3602442d485ab011e16641e087d10b3902460488393014a22c42d040a58b56166c0478599014a169a048c59b011e166404885a10b4e16ac052c3fb0b3902462d5808f0b32166c2d182290b16167415283ff110e16443de80b7093a165c244888907ca167a047c0a50122222404880a506d616a42cd83c105e6023a048c59b012202942d0859f0b3a0bd42d5840b0e2e16a2052c0a50b4d029e407858a814b165c04885a10b3616ac1ce859d008a16a41cb83f303ea162c4398594812316ac2cd84850b520f04048859f06be1672048c3090ef9023e2d585a90b4e092c3e0408786f60892000c0010d19020631e8307060216b201dc28f09ae1e1413c8491007501a616582f70f3a0a2c23c83651109000e131800305b61f9a033c207108e1d5202dc2a500b30f840bd4047908607ca01bc78907b100a61ca822d02ce135412f827f0f86023c12b802905b602ba016c65d060e19e200dc395019d006610981dc802b006400a87170001005600a863680331a2c1ef833b0cb20d8415386030ba61e0c26684cf09461a141a188450c45005630186890002006c242800103c20cec32c8361098a174c0d582a704d60cd41ef840f02da04fc1c081ab093a110422483eb003220dc45581c10b120d4c1aa80a70029006e32c86790ba609f42d540018002192200ac16d03ee04fc1c682a70822106400a8189022a110a00ac06903ee016412e810a8003006c32c82a70002016c19a83df04b60e2c114802d061a174c3de849d094a11b423b8271033e00dc02381b50029011e293868902da0e9c253403786aa1a2200ac7bd094a11dc0cf80a5078e034c1c5825b045211b413882a7027e0764124816f00ca032402c801511361e2c01b842d08c60a7c1d58181086e0c0c0b680e8805b00b42ed82df0bae0f8c088402d871604fc0ef86788037192432c838b00b6174c0c8813f0d16077c027867880031924048805b078e0cd41ef825b0cb20a9c00d8229030a011c2588141080a12742528299091211dc40b819f00b20294054802d06060af406d840f035606b4000857d0b12013c293402d80b6024432c83df054e061420283c704b605040408299048a12c424e8489102e129423b819f01a608a4052805900360cd4169847f0902119c20b8067081e06b405f802d01b615dc04340bf896212741c0839b058205dc1ac40a984520e040da83888123196432482a700b60f1c19a83df04b6061402384b1080a050424e84a5048a0c3c2448477102e067c0698059014a0244241842f05a60c0c23480e881230204237829e80b70cec30285150a26181c12d822906c20a9c076830d021a0bcc02d8185096210140a08081093a12941648245052e122423b8817033e034c02c886b084611bc20d849500ce055c09e8149053e055c0cd832f01221cac11a872680b71814076810d061a181c153833b06c208a402d8475091e067c15780d3102e0924435842708c20b4c181859280b7181c1c5822904b6128c235882504e220fc0ac80810152016c0bc80c1017d02a6054860681a7) (q (ReplayFast.packedGroup 6 0xa9c0078023002e17b2015c005001e17da00ec01d0016001432d401d807a0074015800b0cc900ae01582a705ba124426e82f7034900ae15382dd0922137417b87c0803b0004005865c802f216400f400b800a00040058667004a2184320825b0cea226433c400b801e001400b800b0b7617cc2fb82f5003a0e5c38b83f30bfe180c2f681f5112e0324053401d8016005c007801d0be1002e00b802b10c200f43e4849109ba002c32a88970cb1002e3e48489092e124426e82f505960c5c14c800b0d1100ae43080050c9a18fc33683fb0ce1005e0078005016e005c01180070d11005e007801704f212443e480f10f1a21840fa820301d217b200bc00f002e00ac2ee8219003d00ae10480070112058a00bc20905ea005c01e87c9092213743e0802b0112032a015c2f509ba1f040154017801e0e5c43080cf002d00ae00785fe804b000400785f8802f048c00b8023801e180a002c00f0002222400286030b7617b40b681c301ca17fc1ce848b0bd50016444808f040a031410e80050cca188408787c4800b1e24444888b110e027c0008023043a0814062837f06ea0dc4430803d011e0bcc00280250056070c40980b1000e03941ea86330c3a04140e581390bc900ae17986510caa0a6407180d8804b001437a874f004a171432f8661078a08a401782990ef209da012c3fb017a1872011c0010cba18b433c86730cea057c30d8335000e1ed432784d9054a0f1402c401d800217e430185f5016a17ca00bc2130bd9004605e82c7024e08dc03780d4801f000400e801f002e008c012800f05be1df40158011012219d432080a90ce500ae15d81f9012d004600b801d0046003c3be8269046600ac008887e805700740d8800e8023007c17f8031111203ec0808011020e03c2008c0010022013405d4011838e0fb4431803f043e1d7a007c025002e000400f800f0e2e00e43c681f50e2e00940118017003e0c140f386330c5e01e4089400f8046005c1ee8001001e004401586730cba0aa443884d90502186a015c017001e007c0088305073a00941c3802b09b6135c235847304ca00b412d8299097621e413983b702ee04aa016c0f1002d00ae18287c08023003c000801f002e199c17f8025004619a403c866a801f19b40128023002e000400f801d03660c1433d8645027e014c39a814702920044007804b045e0a8c0364025802e007c01585c70b9e0e7401285c104b61fdc2e2402b8002007c00b85c905fe008c00e88890b7e173c01581b101ca01440fa887e8047005c00f80230b9e00b42e38889021609ec2df85c303ea06ac10983c906721712016c0010b9203842e080258e2e1e3403985be8047005c00f80230f1a07d401281e705be1c5c02786330052189c04e8040804b008c38b80170002007c01c80230f1a1c5c1c980170002007c00e803110ba040401680f5052e009404d8387001a065c43185de804b000400f801d005a217407280310f1a07d400b81ab0f2602cc08b85e5073205c401240238726005c000801f003a008c02a8667012219d4018816d10960e74265827b08b60304431807e80ab008c030801700aa026c03886250c4e0fec314409b8cda22243194055803e005c17f821310961eb426f80550135018600b8001003e01c408580398cce18ac1a583a10cd9008e00b801f00e209ec0fa804f03ce18cc0708624802f000400f81b30cf2174c05586710696005c32c801504fa18dc344871701b5005e00080ab0ce2174c33c801f0d12005c038827b014618dc0fa81ab02da20ac22d80390045005e0008689003e19e4055834b0ba600740d9867f027e014c00b864905321dbc39a80610545005e33f83c7066a02ac33885d30ab6007c38b878d0c6e07d40d5816d1056199422d81510946005c41b405380a6052439a40ab803a02fc15d810b015502fe33288890c6e06ac2e9816d03ee007432c81b101ca07a422c83e10219027644b84dd05520e7417b83c905c201d2048c001012218b203cc3430fca1f02020c0010cba196c330862901c21c5c01e40238052192200ec001004600742e9867f078e010431b81ab02da07dc04e810900f20394440409d800200743328023008218dc33f83c7066a19e400f8659013a1882020c00101a5007600080d3003900ae1ce800108b21eb426f87a300aa15042e48673002e02fa00ec023003a007c01784d909ae11ec3c2810300560a94020884b022a172a020c0010c5a07ac308402f800200bc31688970c5100be1ce800104260154424865c8057000400e8023003e01040818109005e0fc41e6802a805f039400081f501fe0ae411380510c5a047c01740518356084c0f2402f8b7e1e043174023803a000400f82f300e203b4011802f022606f426b87850082042c18540418c4e212c2e1402f804603b40388393003a000400f82f30366044409d830b02260fcc0de81f509b6135c22287850206014431685bf07f6010401e802f0bbd044e1ce8112822304443d841138c6202cc2e6411187260f2c1f741038c52212c2e2402380e2040c085865901da174c31b835b08b206ac1f08022821b03dc342410b87260fcc1f78001038603fc1e682b68207000418540ed80e21f62017c14310c600bc3c740db800219e432486710942123c01c80a387361a1200ec01d00e2007c2e7868905e618cc41c884b0f5a) (ReplayFast.packedGroup 6 0x1842fc401180020054008800b000e006c32e83bd0c9d006e0ff8007000a097c150809900d601741d281730fe203e407e832f049e00ca00ac0010706199400a80070cb221342638489003e22a41714015800a002c33c85d305520a8400086030f06133c222801d0029004600886650552001416f830b0ba60a8417980010706007432c884d099e131c2228489104e03944118015800a000400a8603072a006c0fe843d00c617a200ec0050ba6000400387d30c06085433f8335011e1882008c00505be0c2c00f82f300020e0c00885c5003a192c00387d30bea08540fe83630c2d00764368000802300041ce800505be0c2c150801f05e60ef43d282a909b6136426b84dd08f6101c21880170b861e0c2f981ff008e208c30a80e501d6004200bc4070002001400387d3042a207c00985bb0122019a009c001000e00143e98215103e0e743c185fb0086053a005c00b003d003e00083c1078602bc313400b861a0b7c17c830b00e1002600f80e703c200040048211001d002600480070002007c07381e70ba6196412a84ae8013007c07381e10002014400483c30356079c03f85d2801300042dd8603073a0062002c01f0002002c0048005007e05ac32680ad0b8e00363c184c70ef2086c30c400b807e001433880090cb2174c00f8001000e180c3c184c7091212f43324009800a002433880010706213426387790cd609bc3e34009807e0004408826f000b0024002879f007e000433c85570ab6196444f84cf08e61a141778351069e199444f84d10812133c239846b053207b403982cb063a01f4045400980020e74002879f007e0e0c004864f0a6a14c404d864b09f20ba417d817f09b613641da83c3001a00d406b808308e6113416688550c2a0574013879b042e20ea004c03f0f3e00dc00087f5058a131a002c79f000a1974027803f0a76099c02482f105d620f4049828900ed0016003805f007e00041c1800510f61e240278679006e14ec14c820b050a0124164883d0109001643d80f300020e74003805f070621ec072801f006e20141da83c3022e17b2000c02d000a004c00e889709ae09943c28001007e022402b800710f6007c04380e500aa0252000c005005a004c00e889709b20f740008017055200240038029004a0134140803a8013005c002802d0026007444b84d704ca136423d84db088e137417d839d009600f40118069005608f40d1808d0806002411b81eb01720db412c829707ee014c3fe80390332052c0c74001800a00b4009801d112e136423d82fb0002004c0278007109e002a000c0230346000400f401380f200b40028081073a007c0188007004600bc009803f00b20ee2009c1ff003e0014154802d010200ec02c81950f46039407584d909ba11ec21882a1002300441108012805f007c002802d005e04c401d40318082009400f8005055200b4040830d073a0f74025803d00760164000823b0f4606a426d84d9088a113423d8075039a0b1c0ea80cd048200c404b881d0046115c0dd81b90052067401f806502390276182801e812b00bc01280510fdd020618080798f3e005a038c30d009e1dda02bc0050f92005a01fc649004200fc00f82170c2500fe03c863b000e01c402b84c905e600fc04083c30be1020601f809d0265015e04088a309ae101c03c863b000e00fc2f8809500ad01e603c801f060e18f203cc03f078201c4128813303ea113c31f407180e201e43cf808080f3189401f801f00f2039c109843b0b8101e604f80718c4a1ee4050807100f2001c0104079807e18ec03c802080e300fc31280a100e217c2050c64105fe007a04fc79f0c7d02762f88095007d026e32782990c750266229885e812f009401880f7000900de179803680ef053400f407585020132022c62d0c4e01143144009854e0b4414e800880e70f0444f88030561018618083c3103d017e0fa806080bb097c150805d031601dc148823f03e100ae17a807480430084344401385420da4410817501de004c02f40218042187400f8073060a00ac04b88350052135c20381ce812f007c0398305005620d43db86448123101c1ed82010149023e1ed878301be131a039c66d0f3e01cc336808781e6070a039c0730f3e19b2039c61d019619b410e804f011e01cc34980bd0dee031c0e14073809e187433080bd05fa01cc37b87630e32031c0508706804319543448021010e00ac436866c810f008404881e1010e1a2401583c1089e07d42e7839106c61872048c6330d1219840108307042600ac2e781db07f100861558020811b0a9c16581868113008c00283fb003901fe0fd818c80f7001c0054079848e227a039c0bd01b901c603d84d707f101be068801c80db0f9c3f183c30bdd019e046803a80c3113c02840018002026202cc001041d0156000816880a700040be40518002211a027c00108010136000867c809700042a740418002174201fc0010c8d00f600085528077000430f40398002179a018c0010d0500be0008634805b0004345402b80021a1a012c0010c01008e0008656803b000433b4017800219ba007c001105e1a2a005c00100cd00163318001802e002c325800f0002002c34480070be900060058661002e000400e80170016003c00f85f5000a001c023864d018600ec313401d8c9e001c0124017803a2184015871710c2))) (q (ReplayFast.packedGroup 3 0x104c30a400b801e135c203800a801f0004009839d000622d400785bc8027004400180010c42174c03d865907821f2c33284cd0d32016a008c0110f3e013a008c00300120004338839d0b8e003e00c801e8017227c00040038006002431580010c6e1e7c02240038c5200041c180090c560014001800700be01b42638779003e21f431b40098012002c31b8009001618a404e8001073a0024005800f07060ef44028627000e0142005c2df00020054008800b002617142fa83c303fa09bc40f8000802700041ce83bd0f4a0c0415484db09ae101c00b85f3002616ea00bc40700021e0c00b85c280170004005865d00de) (q (ReplayFast.packedGroup 1 0xc002884f000e007c00480010ce2171c00685f6800f007c00180090002001c0a9864d0ce20f04456833680070004009801100f60e74001800b0b86) (ReplayFast.packedGroup 0 0x42)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13309 : (runProg 6 (evenMask 217) (s13309,get4 s13309 0) p13309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h96 h103 h110 h120 h122 h123 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s13309 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z1533,(R (R (R Z3314 u96 96) u120 120) u127 127),(R (R Z5350 u32 32) u96 96)⟩,⟨(R u4 Z347 4),(R Z1976 u110 110),Z3726,(R (R (R (R Z5643 u32 32) u96 96) u115 115) u120 120)⟩,⟨(R u78 Z686 78),Z2413,Z4228,(R (R Z7303 u46 46) u110 110)⟩,⟨Z1097,(R u53 Z2754 53),(R Z4680 u120 120),Z1097⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),Z3413,(R (R (R (R Z5442 u32 32) u91 91) u96 96) u127 127)⟩,⟨(R u65 Z424 65),(R u103 Z2058 103),Z3778,Z6821⟩,⟨Z722,Z2487,Z4384,(R (R Z7483 u46 46) u110 110)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R u53 Z2819 53),(R (R (R Z4984 u32 32) u79 79) u96 96),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩⟩,⟨⟨(R u68 Z164 68),(R u4 Z1827 4),Z3527,(R (R Z5591 u32 32) u96 96)⟩,⟨Z515,Z2207,Z3861,(R (R Z7023 u46 46) u110 110)⟩,⟨Z885,Z2582,(R (R Z4443 u32 32) u96 96),(R (R Z7682 u46 46) u110 110)⟩,⟨Z1313,(R u57 Z2952 57),(R (R (R Z5115 u32 32) u86 86) u96 96),Z1313⟩⟩,⟨⟨(R u65 Z214 65),(R u117 Z1903 117),Z3613,(R (R (R (R Z5621 u32 32) u96 96) u107 107) u120 120)⟩,⟨(R u68 Z581 68),(R Z2316 u46 46),Z3966,(R (R Z7168 u46 46) u110 110)⟩,⟨(R u68 Z999 68),(R u53 Z2725 53),(R Z4496 u115 115),(R (R (R Z7793 u46 46) u64 64) u110 110)⟩,⟨Z1447,(R u57 (R u53 Z3123 53) 57),(R (R Z5237 u32 32) u96 96),Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1553,Z3337,(R (R Z5389 u107 107) u127 127)⟩,⟨(R u68 Z361 68),(R u103 Z2012 103),Z3733,(R (R (R (R Z5649 u32 32) u96 96) u120 120) u127 127)⟩,⟨Z706,(R u103 Z2429 103),Z4248,(R Z7433 u64 64)⟩,⟨Z1101,(R u53 Z2758 53),(R Z4731 u127 127),Z1101⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),Z1729,Z3422,(R (R (R Z5512 u32 32) u96 96) u107 107)⟩,⟨(R Z461 u14 14),(R u57 Z2095 57),Z3806,Z6901⟩,⟨Z758,Z2498,(R (R Z4421 u32 32) u96 96),Z7506⟩,⟨(R u57 Z1239 57),Z2866,(R (R (R Z4989 u32 32) u79 79) u96 96),(R u57 Z1239 57)⟩⟩,⟨⟨(R u68 Z168 68),(R u4 Z1838 4),Z3563,(R (R (R Z5597 u32 32) u96 96) u127 127)⟩,⟨(R u4 Z548 4),Z2242,Z3874,Z7076⟩,⟨(R Z916 u86 86),(R (R Z2611 u113 113) u122 122),(R (R (R Z4454 u32 32) u96 96) u120 120),(R Z7722 u64 64)⟩,⟨(R (R Z1339 u89 89) u122 122),(R u57 Z2956 57),(R (R (R Z5120 u32 32) u86 86) u96 96),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R Z250 u14 14),(R u117 Z1914 117),Z3671,(R (R Z5626 u32 32) u96 96)⟩,⟨(R Z620 u14 14),Z2321,(R (R (R Z4138 u32 32) u86 86) u96 96),(R (R Z7184 u46 46) u110 110)⟩,⟨(R u68 Z1013 68),(R u53 Z2731 53),(R Z4572 u115 115),(R (R Z7827 u46 46) u110 110)⟩,⟨Z1472,(R (R Z3182 u46 46) u64 64),(R (R (R Z5246 u32 32) u96 96) u127 127),Z1472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1568,Z3353,(R (R (R Z5418 u32 32) u91 91) u96 96)⟩,⟨(R u68 Z377 68),(R u103 Z2027 103),Z3739,(R (R Z5795 u107 107) u127 127)⟩,⟨Z711,Z2461,(R Z4300 u120 120),(R Z7443 u64 64)⟩,⟨Z1177,(R u53 Z2762 53),(R (R (R Z4939 u32 32) u79 79) u96 96),Z1177⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z1762,Z3465,(R (R (R Z5516 u32 32) u96 96) u115 115)⟩,⟨(R u78 Z485 78),(R Z2159 u46 46),Z3829,Z6917⟩,⟨(R u78 Z797 78),(R Z2503 u110 110),(R (R Z4429 u32 32) u96 96),Z7540⟩,⟨(R u57 Z1250 57),(R Z2883 u64 64),(R (R (R Z5025 u79 79) u107 107) u120 120),(R u57 Z1250 57)⟩⟩,⟨⟨(R u68 Z172 68),(R u68 Z1859 68),Z3585,(R (R Z5611 u32 32) u96 96)⟩,⟨(R u4 Z560 4),Z2253,Z3878,(R Z7117 u64 64)⟩,⟨Z935,Z2673,(R (R Z4462 u32 32) u96 96),(R (R Z7759 u46 46) u110 110)⟩,⟨(R Z1367 u59 59),(R u124 (R u123 Z3088 123) 124),(R (R (R Z5125 u32 32) u86 86) u96 96),(R Z1367 u59 59)⟩⟩,⟨⟨Z289,(R Z1945 u46 46),Z3696,(R (R (R Z5631 u32 32) u96 96) u127 127)⟩,⟨(R u78 Z634 78),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R Z4176 u86 86) u120 120),Z7210⟩,⟨(R u117 Z1062 117),(R u117 Z2737 117),(R Z4600 u107 107),(R (R (R Z7839 u46 46) u64 64) u110 110)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R (R Z3207 u110 110) u122 122) u125 125),(R (R Z5340 u32 32) u96 96),(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z1573,Z3375,(R (R (R Z5435 u32 32) u91 91) u96 96)⟩,⟨(R u1 Z392 1),Z2044,Z3762,(R (R (R Z6697 u46 46) u64 64) u110 110)⟩,⟨Z716,(R (R Z2477 u46 46) u64 64),(R Z4344 u91 91),(R Z7460 u64 64)⟩,⟨Z1189,Z2806,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1189⟩⟩,⟨⟨(R u68 Z160 68),Z1773,Z3472,(R (R Z5583 u120 120) u127 127)⟩,⟨Z503,(R (R (R Z2187 u105 105) u110 110) u122 122),Z3837,(R (R Z6942 u46 46) u110 110)⟩,⟨(R u65 Z840 65),(R u57 (R u53 Z2524 53) 57),(R (R (R Z4436 u32 32) u96 96) u107 107),(R Z7642 u64 64)⟩,⟨Z1301,(R u57 Z2927 57),(R (R (R Z5053 u79 79) u120 120) u127 127),Z1301⟩⟩,⟨⟨(R u1 Z180 1),Z1871,Z3593,(R (R (R Z5616 u32 32) u96 96) u127 127)⟩,⟨(R u4 Z566 4),(R u124 Z2280 124),Z3883,Z7158⟩,⟨(R u4 Z986 4),(R u124 Z2707 124),(R (R (R Z4466 u32 32) u96 96) u127 127),(R Z7786 u64 64)⟩,⟨(R (R Z1419 u32 32) u60 60),(R u124 (R Z3104 u122 122) 124),(R (R Z5171 u86 86) u127 127),(R (R Z1419 u32 32) u60 60)⟩⟩,⟨⟨(R u4 Z335 4),(R Z1971 u110 110),Z3718,(R (R (R Z5637 u32 32) u96 96) u127 127)⟩,⟨(R u78 Z680 78),Z2405,(R (R Z4202 u32 32) u96 96),(R (R Z7279 u46 46) u110 110)⟩,⟨Z1082,(R u117 Z2745 117),(R Z4656 u115 115),Z1082⟩,⟨Z1507,(R (R Z3234 u59 59) u64 64),(R (R Z5345 u32 32) u96 96),Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u78 Z1536 78),Z3317,(R (R (R Z5351 u32 32) u96 96) u127 127)⟩,⟨(R u4 Z351 4),(R u103 Z2005 103),Z3729,(R (R (R Z5645 u32 32) u96 96) u115 115)⟩,⟨(R u78 Z690 78),Z2414,Z4232,(R Z7342 u64 64)⟩,⟨Z1098,(R u53 Z2755 53),Z4688,Z1098⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),Z1680,Z3417,(R (R (R Z5505 u91 91) u120 120) u127 127)⟩,⟨Z440,(R Z2082 u120 120),Z3780,(R Z6828 u64 64)⟩,⟨Z723,Z2488,Z4400,(R (R (R Z7485 u46 46) u64 64) u110 110)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R u53 Z2821 53),(R (R (R Z4985 u32 32) u79 79) u96 96),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩⟩,⟨⟨(R u68 Z165 68),(R u4 Z1834 4),Z3530,(R (R Z5592 u32 32) u96 96)⟩,⟨(R (R Z540 u79 79) u91 91),(R Z2210 u59 59),Z3866,(R Z7030 u64 64)⟩,⟨(R Z911 u86 86),Z2585,(R (R Z4446 u32 32) u96 96),(R (R (R Z7684 u46 46) u64 64) u110 110)⟩,⟨Z1325,(R u57 Z2953 57),(R (R (R Z5117 u32 32) u86 86) u96 96),Z1325⟩⟩,⟨⟨Z228,(R u117 Z1905 117),Z3620,(R (R (R Z5623 u32 32) u96 96) u107 107)⟩,⟨(R u68 Z590 68),(R Z2318 u46 46),(R (R (R Z4070 u32 32) u79 79) u96 96),(R (R (R Z7169 u46 46) u64 64) u110 110)⟩,⟨(R u68 Z1008 68),(R u53 Z2726 53),(R Z4500 u120 120),(R Z7795 u64 64)⟩,⟨Z1469,Z3158,(R (R Z5240 u32 32) u96 96),Z1469⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1565,Z3341,(R Z5402 u127 127)⟩,⟨(R u68 Z366 68),(R u103 Z2024 103),Z3735,(R (R (R Z5652 u32 32) u96 96) u127 127)⟩,⟨Z707,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R Z4262 u32 32) u96 96),Z7438⟩,⟨Z1102,(R u53 Z2759 53),(R (R (R (R Z4908 u32 32) u79 79) u86 86) u96 96),Z1102⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),Z1744,Z3424,(R (R Z5513 u32 32) u96 96)⟩,⟨(R Z462 u14 14),Z2136,Z3823,Z6902⟩,⟨(R (R Z779 u14 14) u32 32),Z2499,(R (R Z4422 u32 32) u96 96),Z7510⟩,⟨(R u57 Z1242 57),Z2878,(R (R (R (R Z4990 u32 32) u79 79) u96 96) u127 127),(R u57 Z1242 57)⟩⟩,⟨⟨(R u68 Z169 68),(R u68 Z1848 68),Z3566,(R (R (R Z5608 u32 32) u96 96) u107 107)⟩,⟨(R u4 Z551 4),Z2243,Z3875,Z7077⟩,⟨Z922,Z2666,(R (R (R Z4455 u32 32) u96 96) u120 120),(R (R Z7728 u46 46) u110 110)⟩,⟨(R Z1340 u122 122),(R u124 (R u123 Z3083 123) 124),(R (R (R Z5121 u32 32) u86 86) u96 96),(R Z1340 u122 122)⟩⟩,⟨⟨(R u78 Z269 78),Z1924,Z3675,(R (R (R Z5627 u32 32) u96 96) u115 115)⟩,⟨(R u78 Z631 78),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z4140 u32 32) u86 86) u96 96),(R Z7187 u64 64)⟩,⟨(R u53 Z1027 53),(R u53 Z2732 53),(R Z4576 u120 120),(R (R (R Z7829 u46 46) u64 64) u110 110)⟩,⟨Z1473,(R Z3183 u46 46),(R (R (R Z5314 u32 32) u91 91) u96 96),Z1473⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1569,Z3355,(R (R (R Z5431 u32 32) u91 91) u96 96)⟩,⟨(R u68 Z378 68),(R u103 Z2028 103),Z3741,(R (R Z5798 u107 107) u120 120)⟩,⟨Z712,Z2463,(R Z4309 u127 127),(R (R Z7449 u46 46) u110 110)⟩,⟨Z1178,(R u117 Z2784 117),(R (R Z4951 u79 79) u127 127),Z1178⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z1763,Z3469,(R (R (R Z5517 u32 32) u96 96) u120 120)⟩,⟨Z490,(R Z2161 u46 46),Z3830,Z6923⟩,⟨(R u78 Z799 78),(R Z2506 u110 110),(R (R Z4430 u32 32) u96 96),(R Z7545 u64 64)⟩,⟨Z1288,(R u57 Z2917 57),(R (R (R Z5028 u79 79) u107 107) u127 127),Z1288⟩⟩,⟨⟨(R u68 Z173 68),(R u68 Z1860 68),Z3586,(R (R (R Z5612 u32 32) u96 96) u115 115)⟩,⟨(R u4 Z561 4),(R Z2267 u60 60),Z3880,Z7122⟩,⟨Z940,Z2678,(R (R Z4463 u32 32) u96 96),(R (R Z7763 u46 46) u110 110)⟩,⟨Z1394,(R u124 Z3095 124),(R (R (R (R Z5126 u32 32) u86 86) u96 96) u127 127),Z1394⟩⟩,⟨⟨Z295,(R Z1948 u46 46),Z3710,(R (R Z5632 u32 32) u96 96)⟩,⟨(R u78 Z635 78),Z2401,(R Z4184 u86 86),(R Z7237 u64 64)⟩,⟨(R u117 Z1064 117),(R u117 Z2740 117),(R (R Z4608 u107 107) u120 120),(R (R Z7843 u46 46) u110 110)⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R Z5342 u32 32) u96 96),(R (R Z1498 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z1601 u91 91) u96 96) u127 127),Z3376,(R (R (R Z5436 u32 32) u91 91) u96 96)⟩,⟨(R u1 Z396 1),Z2046,Z3763,Z6782⟩,⟨Z717,(R (R Z2478 u46 46) u64 64),(R (R Z4370 u32 32) u96 96),(R (R Z7475 u46 46) u110 110)⟩,⟨Z1195,(R u53 Z2807 53),(R (R (R Z4981 u32 32) u79 79) u96 96),Z1195⟩⟩,⟨⟨(R u68 Z161 68),Z1779,Z3489,(R (R Z5588 u32 32) u96 96)⟩,⟨Z506,(R (R Z2188 u110 110) u122 122),Z3840,(R Z6991 u64 64)⟩,⟨Z864,Z2560,(R (R Z4438 u32 32) u96 96),(R Z7666 u64 64)⟩,⟨Z1303,(R u57 Z2928 57),(R (R (R Z5075 u32 32) u86 86) u96 96),Z1303⟩⟩,⟨⟨(R u1 Z181 1),(R u53 Z1879 53),Z3594,(R (R (R Z5617 u32 32) u96 96) u107 107)⟩,⟨(R u68 Z574 68),(R u124 Z2284 124),Z3884,(R (R Z7159 u46 46) u110 110)⟩,⟨(R u4 Z987 4),(R u53 Z2721 53),(R (R (R Z4467 u32 32) u96 96) u127 127),(R (R Z7787 u46 46) u110 110)⟩,⟨(R (R Z1420 u32 32) u60 60),(R u57 (R u53 Z3110 53) 57),(R (R Z5177 u86 86) u127 127),(R (R Z1420 u32 32) u60 60)⟩⟩,⟨⟨(R u4 Z339 4),(R Z1972 u110 110),Z3719,(R (R (R Z5639 u32 32) u96 96) u120 120)⟩,⟨(R u78 Z681 78),Z2407,(R (R Z4204 u32 32) u96 96),(R (R Z7287 u46 46) u110 110)⟩,⟨Z1087,(R u117 Z2751 117),(R Z4660 u120 120),Z1087⟩,⟨Z1509,(R Z3235 u64 64),(R (R Z5346 u32 32) u96 96),Z1509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u78 Z1545 78),Z3323,(R Z5362 u127 127)⟩,⟨(R u4 Z352 4),(R u103 Z2008 103),Z3730,(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127)⟩,⟨(R (R u78 Z700 78) u110 110),Z2417,(R Z4236 u115 115),(R Z7352 u64 64)⟩,⟨Z1099,(R u53 Z2756 53),(R Z4704 u115 115),Z1099⟩⟩,⟨⟨Z88,(R u65 Z1689 65),Z3418,(R (R Z5509 u32 32) u96 96)⟩,⟨Z450,(R u57 Z2086 57),Z3782,(R (R Z6878 u46 46) u110 110)⟩,⟨Z728,Z2489,(R Z4408 u120 120),Z7503⟩,⟨(R (R Z1233 u96 96) u120 120),(R u117 (R u103 Z2848 103) 117),(R (R (R (R Z4986 u32 32) u79 79) u96 96) u115 115),(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R u68 Z166 68),(R u4 Z1836 4),Z3531,(R (R (R Z5594 u32 32) u96 96) u120 120)⟩,⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R Z2212 u59 59),Z3868,(R (R Z7031 u46 46) u110 110)⟩,⟨(R Z913 u86 86),(R (R Z2607 u113 113) u122 122),(R (R (R Z4450 u32 32) u96 96) u115 115),(R Z7686 u64 64)⟩,⟨(R (R Z1337 u89 89) u122 122),(R u57 Z2954 57),(R (R (R (R Z5118 u32 32) u86 86) u96 96) u107 107),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨Z244,(R u117 Z1907 117),Z3629,(R (R (R (R Z5624 u32 32) u96 96) u107 107) u127 127)⟩,⟨Z599,(R Z2319 u46 46),(R (R (R Z4072 u32 32) u79 79) u96 96),Z7173⟩,⟨(R u68 Z1010 68),(R u53 Z2728 53),Z4508,(R (R Z7812 u46 46) u110 110)⟩,⟨Z1470,(R (R Z3179 u46 46) u64 64),(R (R (R Z5243 u32 32) u96 96) u120 120),Z1470⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1566,Z3351,(R Z5407 u127 127)⟩,⟨(R u68 Z372 68),(R u103 Z2025 103),Z3737,(R Z5697 u127 127)⟩,⟨Z708,Z2454,(R (R Z4264 u32 32) u96 96),Z7439⟩,⟨Z1129,(R u53 Z2760 53),(R (R (R Z4924 u32 32) u79 79) u96 96),Z1129⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z1755,Z3441,(R (R Z5514 u32 32) u96 96)⟩,⟨(R Z466 u14 14),Z2145,Z3826,Z6908⟩,⟨(R Z780 u14 14),Z2500,(R (R Z4423 u32 32) u96 96),(R Z7511 u64 64)⟩,⟨(R u57 Z1244 57),(R Z2880 u64 64),(R Z4994 u79 79),(R u57 Z1244 57)⟩⟩,⟨⟨(R u68 Z170 68),(R u68 Z1851 68),Z3575,(R (R Z5609 u32 32) u96 96)⟩,⟨(R u4 Z554 4),Z2247,Z3876,(R (R Z7078 u46 46) u110 110)⟩,⟨Z924,Z2667,(R (R (R Z4456 u32 32) u96 96) u120 120),(R (R (R Z7729 u46 46) u64 64) u110 110)⟩,⟨(R Z1364 u59 59),(R u124 (R u123 Z3084 123) 124),(R (R (R (R Z5122 u32 32) u86 86) u96 96) u115 115),(R Z1364 u59 59)⟩⟩,⟨⟨(R Z277 u86 86),Z1931,Z3677,(R (R (R Z5628 u32 32) u96 96) u120 120)⟩,⟨(R u78 Z632 78),(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z4152 u86 86),Z7193⟩,⟨(R u53 Z1032 53),(R u53 Z2735 53),(R Z4592 u107 107),(R (R Z7833 u46 46) u110 110)⟩,⟨Z1487,Z3199,(R (R Z5327 u32 32) u96 96),Z1487⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z1571,Z3359,(R (R (R Z5433 u32 32) u91 91) u96 96)⟩,⟨(R u68 Z379 68),(R u103 Z2029 103),Z3756,(R (R (R Z5813 u107 107) u120 120) u127 127)⟩,⟨Z713,Z2472,(R Z4311 u127 127),Z7454⟩,⟨Z1181,(R u117 Z2785 117),(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),Z1181⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z1764,Z3470,(R (R Z5519 u32 32) u96 96)⟩,⟨Z493,(R (R (R Z2183 u105 105) u110 110) u122 122),Z3833,(R (R Z6928 u46 46) u110 110)⟩,⟨(R (R Z809 u79 79) u96 96),(R u57 (R u53 Z2512 53) 57),(R (R Z4431 u32 32) u96 96),(R (R Z7561 u46 46) u110 110)⟩,⟨Z1294,(R u57 Z2918 57),(R (R Z5032 u79 79) u120 120),Z1294⟩⟩,⟨⟨(R u68 Z174 68),(R u68 Z1862 68),Z3589,(R (R (R Z5613 u32 32) u96 96) u120 120)⟩,⟨(R u4 Z563 4),(R Z2268 u60 60),Z3881,(R (R Z7124 u46 46) u110 110)⟩,⟨(R (R Z967 u91 91) u115 115),Z2679,(R (R Z4464 u32 32) u96 96),(R (R (R Z7765 u46 46) u64 64) u110 110)⟩,⟨Z1396,(R u124 Z3097 124),(R (R Z5157 u86 86) u107 107),Z1396⟩⟩,⟨⟨(R Z304 u39 39),(R Z1949 u46 46),Z3712,(R (R (R Z5634 u32 32) u96 96) u120 120)⟩,⟨(R Z651 u79 79),Z2402,Z4192,(R (R Z7261 u46 46) u110 110)⟩,⟨(R u117 Z1067 117),(R u117 Z2741 117),(R Z4616 u107 107),(R (R (R Z7845 u46 46) u64 64) u110 110)⟩,⟨Z1500,(R (R Z3232 u59 59) u64 64),(R (R (R Z5343 u32 32) u96 96) u107 107),Z1500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),Z3382,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120)⟩,⟨(R u1 Z398 1),Z2047,Z3775,Z6794⟩,⟨Z718,(R (R Z2480 u46 46) u64 64),(R (R Z4372 u32 32) u96 96),(R (R Z7479 u46 46) u110 110)⟩,⟨Z1198,(R u53 Z2808 53),(R (R (R (R Z4982 u32 32) u79 79) u96 96) u107 107),Z1198⟩⟩,⟨⟨(R u68 Z162 68),(R Z1790 u39 39),Z3491,(R (R (R Z5589 u32 32) u96 96) u107 107)⟩,⟨Z512,Z2194,Z3841,(R (R Z7005 u46 46) u110 110)⟩,⟨Z877,Z2576,(R (R Z4440 u32 32) u96 96),(R Z7672 u64 64)⟩,⟨Z1305,(R (R u57 Z2929 57) u59 59),(R (R (R (R Z5089 u32 32) u86 86) u91 91) u96 96),Z1305⟩⟩,⟨⟨(R u65 Z202 65),(R u53 Z1891 53),Z3595,(R (R (R Z5618 u32 32) u96 96) u107 107)⟩,⟨(R u68 Z577 68),(R Z2290 u107 107),Z3885,(R Z7162 u64 64)⟩,⟨(R u4 Z989 4),(R u53 Z2722 53),(R (R (R Z4468 u32 32) u96 96) u127 127),(R Z7790 u64 64)⟩,⟨(R u124 Z1435 124),(R u57 (R u53 Z3116 53) 57),(R (R Z5195 u32 32) u96 96),(R u124 Z1435 124)⟩⟩,⟨⟨(R u4 Z345 4),(R Z1974 u110 110),Z3722,(R (R Z5641 u32 32) u96 96)⟩,⟨(R u78 Z683 78),Z2408,Z4208,(R (R (R Z7289 u46 46) u64 64) u110 110)⟩,⟨Z1090,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4671 u127 127),Z1090⟩,⟨Z1518,(R Z3237 u59 59),(R (R (R Z5347 u32 32) u96 96) u115 115),Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1548 u86 86) u96 96),Z3331,(R Z5381 u127 127)⟩,⟨(R u4 Z353 4),(R u103 Z2011 103),Z3732,(R (R (R Z5648 u32 32) u96 96) u120 120)⟩,⟨(R (R u78 Z704 78) u110 110),Z2420,(R Z4240 u120 120),(R Z7369 u64 64)⟩,⟨Z1100,(R u53 Z2757 53),(R Z4716 u120 120),Z1100⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),Z1712,Z3420,(R (R Z5511 u32 32) u96 96)⟩,⟨Z456,(R u57 Z2089 57),Z3801,(R (R (R Z6880 u46 46) u64 64) u110 110)⟩,⟨Z731,Z2497,(R Z4419 u127 127),Z7504⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z2865,(R (R (R (R Z4987 u32 32) u79 79) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩⟩,⟨⟨(R u68 Z167 68),(R u4 Z1837 4),Z3540,(R (R Z5596 u32 32) u96 96)⟩,⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R Z2215 u59 59),Z3873,(R (R (R Z7033 u46 46) u64 64) u110 110)⟩,⟨(R Z915 u86 86),(R (R Z2608 u113 113) u122 122),(R (R (R Z4452 u32 32) u96 96) u115 115),(R Z7687 u64 64)⟩,⟨(R (R Z1338 u89 89) u122 122),(R u57 Z2955 57),(R (R (R Z5119 u32 32) u86 86) u96 96),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R Z249 u14 14),(R u117 (R u103 Z1911 103) 117),Z3642,(R (R Z5625 u32 32) u96 96)⟩,⟨Z615,(R Z2320 u46 46),(R Z4124 u86 86),Z7179⟩,⟨(R u68 Z1012 68),(R u53 Z2729 53),(R Z4556 u107 107),(R (R Z7819 u46 46) u110 110)⟩,⟨Z1471,(R Z3180 u64 64),(R (R Z5245 u32 32) u96 96),Z1471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1567,Z3352,(R (R Z5414 u120 120) u127 127)⟩,⟨(R u68 Z373 68),(R u103 Z2026 103),Z3738,(R (R Z5792 u107 107) u120 120)⟩,⟨Z710,Z2459,Z4268,(R (R Z7440 u46 46) u110 110)⟩,⟨Z1151,(R u53 Z2761 53),(R Z4938 u79 79),Z1151⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),Z1761,Z3446,(R (R Z5515 u32 32) u96 96)⟩,⟨(R u78 Z479 78),(R Z2157 u46 46),Z3827,(R (R Z6913 u46 46) u110 110)⟩,⟨(R (R Z784 u14 14) u32 32),(R Z2502 u110 110),(R (R Z4424 u32 32) u96 96),(R (R Z7535 u46 46) u110 110)⟩,⟨(R u57 Z1248 57),(R Z2881 u64 64),(R (R Z5021 u79 79) u107 107),(R u57 Z1248 57)⟩⟩,⟨⟨(R u68 Z171 68),(R u68 Z1853 68),Z3583,(R (R Z5610 u32 32) u96 96)⟩,⟨(R u4 Z557 4),Z2249,Z3877,(R Z7081 u64 64)⟩,⟨Z930,Z2672,(R (R Z4461 u32 32) u96 96),(R (R Z7737 u46 46) u110 110)⟩,⟨(R Z1366 u59 59),(R u124 (R u123 Z3086 123) 124),(R (R (R (R Z5123 u32 32) u86 86) u96 96) u120 120),(R Z1366 u59 59)⟩⟩,⟨⟨Z281,Z1937,Z3692,(R (R Z5630 u32 32) u96 96)⟩,⟨(R u78 Z633 78),(R (R Z2345 u110 110) u125 125),(R Z4168 u86 86),(R (R Z7198 u46 46) u110 110)⟩,⟨(R u53 Z1038 53),(R u53 Z2736 53),(R Z4596 u107 107),(R (R Z7837 u46 46) u110 110)⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R (R Z3205 u110 110) u122 122) u125 125),Z5334,(R (R Z1495 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z1572,Z3373,(R (R (R (R Z5434 u32 32) u91 91) u96 96) u107 107)⟩,⟨(R u1 Z389 1),Z2030,Z3758,(R (R Z5834 u120 120) u127 127)⟩,⟨Z714,(R (R Z2475 u46 46) u64 64),(R (R (R Z4318 u32 32) u91 91) u96 96),(R (R Z7457 u46 46) u110 110)⟩,⟨Z1186,(R u117 Z2787 117),(R (R (R Z4966 u32 32) u79 79) u96 96),Z1186⟩⟩,⟨⟨(R u4 Z158 4),Z1765,Z3471,(R (R (R Z5520 u32 32) u96 96) u127 127)⟩,⟨Z500,(R (R (R Z2185 u105 105) u110 110) u122 122),Z3835,Z6937⟩,⟨(R u1 Z817 1),(R u57 (R u53 Z2518 53) 57),(R (R Z4432 u32 32) u96 96),(R (R Z7619 u46 46) u110 110)⟩,⟨Z1296,(R u57 Z2926 57),(R (R Z5035 u79 79) u127 127),Z1296⟩⟩,⟨⟨(R u1 Z176 1),(R u68 Z1863 68),Z3591,(R (R Z5615 u32 32) u96 96)⟩,⟨(R u4 Z564 4),Z2279,Z3882,(R Z7127 u64 64)⟩,⟨Z970,(R u124 Z2706 124),(R (R (R Z4465 u32 32) u96 96) u127 127),(R (R Z7783 u46 46) u110 110)⟩,⟨Z1397,(R u124 Z3098 124),(R (R (R Z5164 u86 86) u107 107) u127 127),Z1397⟩⟩,⟨⟨(R Z328 u79 79),(R Z1950 u46 46),Z3713,(R (R Z5636 u32 32) u96 96)⟩,⟨(R u78 Z679 78),Z2404,Z4200,(R Z7264 u64 64)⟩,⟨Z1079,(R u117 Z2744 117),(R (R Z4619 u107 107) u127 127),(R (R (R Z7850 u46 46) u64 64) u110 110)⟩,⟨Z1505,(R (R Z3233 u59 59) u64 64),(R (R Z5344 u32 32) u96 96),Z1505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z1603 u79 79) u96 96) u127 127),Z3412,(R (R (R Z5441 u32 32) u91 91) u96 96)⟩,⟨(R u65 Z415 65),(R Z2055 u39 39),Z3776,Z6820⟩,⟨Z719,Z2485,Z4376,(R Z7482 u64 64)⟩,⟨(R (R Z1229 u86 86) u96 96),(R u53 Z2817 53),(R (R (R Z4983 u32 32) u79 79) u96 96),(R (R Z1229 u86 86) u96 96)⟩⟩,⟨⟨(R u68 Z163 68),(R (R Z1815 u107 107) u115 115),Z3498,(R (R Z5590 u32 32) u96 96)⟩,⟨Z514,Z2198,Z3854,(R Z7008 u64 64)⟩,⟨Z882,Z2581,(R (R Z4442 u32 32) u96 96),(R Z7677 u64 64)⟩,⟨Z1310,(R u57 Z2951 57),(R (R (R Z5102 u32 32) u86 86) u96 96),Z1310⟩⟩,⟨⟨(R u65 Z213 65),(R u117 (R u103 Z1900 103) 117),Z3596,(R (R (R Z5619 u32 32) u96 96) u107 107)⟩,⟨(R u68 Z580 68),Z2295,Z3886,(R Z7166 u64 64)⟩,⟨(R u4 Z990 4),(R u53 Z2724 53),(R Z4480 u107 107),(R (R Z7791 u46 46) u110 110)⟩,⟨(R u124 Z1436 124),(R u57 (R u53 Z3122 53) 57),(R (R Z5222 u32 32) u96 96),(R u124 Z1436 124)⟩⟩,⟨⟨(R u4 Z346 4),(R Z1975 u110 110),Z3725,(R (R (R Z5642 u32 32) u96 96) u127 127)⟩,⟨(R u78 Z684 78),Z2411,Z4216,Z7298⟩,⟨Z1093,Z2753,(R Z4676 u115 115),Z1093⟩,⟨(R u78 Z1532 78),(R u124 Z3302 124),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u78 Z1532 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13309 ok13309)
