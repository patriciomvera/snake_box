import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s22762 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119855693643820) (lf 90117) (lf 90117)) (node (lf 3825606697) (lf 9298167921729048674362) (lf 3825606697) (lf 3825606697)) (node (lf 51132995510293) (lf 1153025967741452302) (lf 51132995510293) (lf 51132995510293)) (lf 2023635)) (node (node (lf 11476885643) (lf 981897977524863054) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025317) (lf 9298194964217533874272) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101305051) (lf 7231916398394055458848) (lf 15101305051) (lf 15101305051)) (lf 2072701)) (node (node (lf 12282175639) (lf 1135032459483644004) (lf 12282175639) (lf 12282175639)) (node (lf 12819325111) (lf 1022435872735952918) (lf 12819325111) (lf 12819325111)) (node (lf 843875) (lf 1153025970560024632) (lf 843875) (lf 843875)) (lf 3326231)) (node (node (lf 12819112079) (lf 1035953265466703916) (lf 12819112079) (lf 12819112079)) (node (lf 15638012101) (lf 999903577525436478) (lf 15638012101) (lf 15638012101)) (lf 1958115) (lf 3473755))) (node (node (node (lf 7158066364012550996100) (lf 139646903238700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1532075) (lf 9298122896727891165262) (lf 1532075) (lf 1532075)) (node (lf 135804250415255) (lf 6493974571253223391252) (lf 135804250415255) (lf 135804250415255)) (lf 2072821)) (node (node (lf 13892722831) (lf 125351037140999) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 1022405085738827788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825364451407) (lf 1153030366995988512) (lf 69825364451407) (lf 69825364451407)) (lf 9445881521099734106334)) (node (node (lf 10805780631) (lf 1144052852877934716) (lf 10805780631) (lf 10805780631)) (node (lf 466977) (lf 1022418281220735008) (lf 466977) (lf 466977)) (node (lf 9003056068993060733092) (lf 1153043563148984382) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3227943)) (node (node (lf 999903581619536014) (lf 8486430114392524308532) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 15906611397) (lf 140752723689542) (lf 15906611397) (lf 15906611397)) (lf 8389500973) (lf 3424615))) (node (node (node (lf 1368199) (lf 1144013270459334708) (lf 1368199) (lf 1368199)) (node (lf 1071953479747289230) (lf 1026943867054456916) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53332287348761) (lf 140747421122580) (lf 53332287348761) (lf 53332287348761)) (lf 17114783975)) (node (node (lf 9731956877) (lf 1135024762163740677) (lf 9731956877) (lf 9731956877)) (node (lf 3825655861) (lf 1022421578547707918) (lf 3825655861) (lf 3825655861)) (node (lf 17114587355) (lf 6789194543922755797030) (lf 17114587355) (lf 17114587355)) (lf 3260675)) (node (node (lf 1794203) (lf 1144014369366392876) (lf 1794203) (lf 1794203)) (node (lf 15369576645) (lf 1022435873675477028) (lf 15369576645) (lf 15369576645)) (node (lf 62129454243941) (lf 140752387293264) (lf 62129454243941) (lf 62129454243941)) (lf 3195205)) (node (node (lf 12013854883) (lf 8486340043499488362550) (lf 12013854883) (lf 12013854883)) (node (lf 100949364644900102929432590) (lf 1044959923018727518) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16175194319) (lf 3219847))) (node (node (node (lf 1253509) (lf 981886982408585274) (lf 1253509) (lf 1253509)) (node (lf 12550856883) (lf 9371972927815693402198) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357895706) (lf 1153025968278323222) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 15638143161)) (node (node (lf 14161207443) (lf 1144034161180262490) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 1022425976996937748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600517712) (lf 8560118009296671146032) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326221)) (node (node (lf 14832378005) (lf 119852807913516) (lf 14832378005) (lf 14832378005)) (node (lf 8486466157489772093574) (lf 124806381568048) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16175145129) (lf 3375445)) (node (node (lf 88859811120682653817520134) (lf 8412643141396086767674) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 101553901350691461298454544) (lf 1153025967607234572) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1153054011731837160) (lf 100064618266629)))) (node (node (node (node (lf 548871) (lf 125353251864620) (lf 548871) (lf 548871)) (node (lf 11879653543) (lf 9298194943326812946490) (lf 11879653543) (lf 11879653543)) (node (lf 1761367) (lf 990869989521752078) (lf 1761367) (lf 1761367)) (lf 2056371)) (node (node (lf 1206973497100812292) (lf 1035941173053407310) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1098979476296319124) (lf 9372081019704308629600) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843421) (lf 1153018272367902752) (lf 1843421) (lf 1843421)) (lf 1153060609606975708)) (node (node (lf 7896026202252887867526) (lf 1080990363466727526) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17114325179) (lf 1022405086678351898) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 8191345261806441168952) (lf 1859779) (lf 1859779)) (lf 3277083)) (node (node (lf 12819062935) (lf 1080990361923141676) (lf 12819062935) (lf 12819062935)) (node (lf 1695947) (lf 124807723745348) (lf 1695947) (lf 1695947)) (lf 1859787) (lf 3318163))) (node (node (node (lf 565253) (lf 98964972666932) (lf 565253) (lf 565253)) (node (lf 3288703013) (lf 9298140911126400680014) (lf 3288703013) (lf 3288703013)) (node (lf 135804653068439) (lf 1153009475469443092) (lf 135804653068439) (lf 135804653068439)) (lf 16980549813)) (node (node (lf 1695887) (lf 131950455947348) (lf 1695887) (lf 1695887)) (node (lf 101717107859607) (lf 1022424876948422668) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195727) (lf 1153040262600785952) (lf 123710025195727) (lf 123710025195727)) (lf 9408965512754617893054)) (node (node (lf 14563877013) (lf 1135006070465789996) (lf 14563877013) (lf 14563877013)) (node (lf 1597507) (lf 124805307826208) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 990900775847329862) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473717)) (node (node (lf 6509830161) (lf 8855401024664405458996) (lf 6509830161) (lf 6509830161)) (node (lf 129757137682628) (lf 124809468690512) (lf 129757137682628) (lf 129757137682628)) (lf 16980484325) (lf 3457387))) (node (node (node (lf 204817) (lf 981884783385329718) (lf 204817) (lf 204817)) (node (lf 1450033) (lf 1144039658134208596) (lf 1450033) (lf 1450033)) (node (lf 12691792317210304249880) (lf 6789122477532624715798) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 16577781943)) (node (node (lf 11879456909) (lf 1144031962157006934) (lf 11879456909) (lf 11879456909)) (node (lf 12416639145) (lf 1022435872199081998) (lf 12416639145) (lf 12416639145)) (node (lf 9371954918371161194702) (lf 8560118003799113007142) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3383707)) (node (node (lf 12550627475) (lf 981886979388424236) (lf 12550627475) (lf 12550627475)) (node (lf 98530627489893313900199942) (lf 1022413883576811558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807456308923179341512744) (lf 1153043565162250332) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162439)) (node (node (lf 88255274414894044026257412) (lf 9298086854736732602422) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1071978770998051014) (lf 5903597691702104670220) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1958119) (lf 3441021))) (node (node (node (lf 1384593) (lf 1035930177802911802) (lf 1384593) (lf 1384593)) (node (lf 12550824083) (lf 8412724223781565628506) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675210) (lf 8191345243114743496726) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1108019664322756792)) (node (node (lf 1220629) (lf 1135030260326170720) (lf 1220629) (lf 1220629)) (node (lf 8389091381) (lf 1022439171136667668) (lf 8389091381) (lf 8389091381)) (node (lf 141302345490649) (lf 8560145030894435418160) (lf 141302345490649) (lf 141302345490649)) (lf 3260687)) (node (node (lf 990879889287708812) (lf 138546787287084) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5436416071) (lf 140749300326448) (lf 5436416071) (lf 5436416071)) (lf 892971) (lf 3408215)) (node (node (lf 12282290339) (lf 1008908577555513402) (lf 12282290339) (lf 12282290339)) (node (lf 6107603027) (lf 8191029986742780477454) (lf 6107603027) (lf 6107603027)) (lf 1153054011597586608) (lf 100064484048940)))) (node (node (node (node (lf 286739) (lf 131948911886341) (lf 286739) (lf 286739)) (node (lf 12416524453) (lf 9372080998813587701818) (lf 12416524453) (lf 12416524453)) (node (lf 103367511432038939215151174) (lf 1153040261392826382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9224480056518695862450)) (node (node (lf 1155211) (lf 1135020364721520718) (lf 1155211) (lf 1155211)) (node (lf 1499191) (lf 9298240002412830916708) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 8560118000500578123808) (lf 53332690034775) (lf 53332690034775)) (lf 14093884496544902529118)) (node (node (lf 5972893719) (lf 1135039055815114757) (lf 5972893719) (lf 5972893719)) (node (lf 2089151) (lf 1022425977399590938) (lf 2089151) (lf 2089151)) (node (lf 107598678076773038304280644) (lf 1153030369009254462) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277089)) (node (node (lf 14966841499) (lf 1144046255204073516) (lf 14966841499) (lf 14966841499)) (node (lf 13893198019) (lf 1044959921273897028) (lf 13893198019) (lf 13893198019)) (lf 1663147) (lf 3514795))) (node (node (node (lf 1613957) (lf 1026919680013271092) (lf 1613957) (lf 1613957)) (node (lf 12819243175) (lf 9298185947122674466894) (lf 12819243175) (lf 12819243175)) (node (lf 9076798002144061571222) (lf 7010555462912068419604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8523800631)) (node (node (lf 3288473615) (lf 139646433132549) (lf 3288473615) (lf 3288473615)) (node (lf 135801968320663) (lf 1044959917515800588) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202833862871) (lf 8117360116132747804708) (lf 140202833862871) (lf 140202833862871)) (lf 17249067233)) (node (node (lf 1269787) (lf 100061195714604) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 140752723378208) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 8191345269503022563398) (lf 131407143297191) (lf 131407143297191)) (lf 3277113)) (node (node (lf 1843361) (lf 9298185932829023305780) (lf 1843361) (lf 1843361)) (node (lf 1062970471896088716) (lf 1022438076188426328) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 7584211047) (lf 3457393))) (node (node (node (lf 598041) (lf 1135007169977434117) (lf 598041) (lf 598041)) (node (lf 1466419) (lf 1144046255204073556) (lf 1466419) (lf 1466419)) (node (lf 14564384921) (lf 747680006884605974) (lf 14564384921) (lf 14564384921)) (lf 17248985305)) (node (node (lf 1812111379) (lf 1026940570868416602) (lf 1812111379) (lf 1812111379)) (node (lf 833265998702641304) (lf 140752723230734) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332690051105) (lf 8191246172719034187814) (lf 53332690051105) (lf 53332690051105)) (lf 3260681)) (node (node (lf 14698373275) (lf 1080966172666970156) (lf 14698373275) (lf 14698373275)) (node (lf 118211393167559) (lf 124805710479398) (lf 118211393167559) (lf 118211393167559)) (lf 15638257893) (lf 3440975)) (node (node (lf 810740302977712260) (lf 9298122883533751631926) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1071978770998018190) (lf 6493974566855176880140) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1974385) (lf 3383707))) (node (node (node (lf 1646761) (lf 1135009369605242938) (lf 1646761) (lf 1646761)) (node (lf 3825639445) (lf 9371954915616207143002) (lf 3825639445) (lf 3825639445)) (node (lf 9224371956382669815962) (lf 1153018271965249562) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1024123)) (node (node (lf 12147925139) (lf 1144037459715145824) (lf 12147925139) (lf 12147925139)) (node (lf 1024045) (lf 1022405086409916438) (lf 1024045) (lf 1024045)) (node (lf 141302345474209) (lf 140749300170800) (lf 141302345474209) (lf 141302345474209)) (lf 3227925)) (node (node (lf 120957017686156) (lf 1008926169741606956) (lf 120957017686156) (lf 120957017686156)) (node (lf 7047028805) (lf 1022421581366280248) (lf 7047028805) (lf 7047028805)) (lf 811083) (lf 3178841)) (node (node (lf 1384489) (lf 8265105217603160948794) (lf 1384489) (lf 1384489)) (node (lf 14430134419) (lf 720654011073822734) (lf 14430134419) (lf 14430134419)) (lf 111830139851395718072385586) (lf 102263641554988)))) (node (node (node (node (lf 1597575) (lf 138546786959365) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 1135020364117213262) (lf 15637881001) (lf 15637881001)) (node (lf 119311441748167) (lf 1153043559927758862) (lf 119311441748167) (lf 119311441748167)) (lf 8389566517)) (node (node (lf 9961593089371192508422) (lf 117656804573268) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 31339772698647) (lf 9372081023002843512934) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825498701911) (lf 8560145022098342395936) (lf 69825498701911) (lf 69825498701911)) (lf 115457101795695841518534718)) (node (node (lf 3825475609) (lf 1144046255808168048) (lf 3825475609) (lf 3825475609)) (node (lf 4228325425) (lf 140752723329050) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076771388835266596) (lf 8191327250706466537534) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260709)) (node (node (lf 14966841487) (lf 8486340042399976734772) (lf 14966841487) (lf 14966841487)) (node (lf 14698504331) (lf 1022435875957178438) (lf 14698504331) (lf 14698504331)) (lf 8389533805) (lf 3457381))) (node (node (node (lf 319495) (lf 1135006070465789957) (lf 319495) (lf 319495)) (node (lf 16040583345) (lf 1080981565829988436) (lf 16040583345) (lf 16040583345)) (node (lf 1777753) (lf 1153025968144105492) (lf 1777753) (lf 1777753)) (lf 2089207)) (node (node (lf 5435957261) (lf 981902375571374166) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 1022401787338113038) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114603743) (lf 855774094523088932) (lf 17114603743) (lf 17114603743)) (lf 17248952545)) (node (node (lf 1270064576834265098) (lf 1026920777309929516) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 11953868501719538221060) (lf 1022418281489170468) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8781695141208057757862) (lf 140751984590928) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3350935)) (node (node (lf 2617548835) (lf 9298239976024551850036) (lf 2617548835) (lf 2617548835)) (node (lf 44535523106831) (lf 140754334449752) (lf 44535523106831) (lf 44535523106831)) (lf 7449927759) (lf 3473779))) (node (node (node (lf 1253511) (lf 927843786880041018) (lf 1253511) (lf 1253511)) (node (lf 12282405043) (lf 9371927891819419615318) (lf 12282405043) (lf 12282405043)) (node (lf 1794139) (lf 828744800177422358) (lf 1794139) (lf 1794139)) (lf 16443449529)) (node (node (lf 12013707411) (lf 1135026961187028997) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078634) (lf 1022407285298987028) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555800657) (lf 7010591507102250238000) (lf 53332555800657) (lf 53332555800657)) (lf 3195149)) (node (node (lf 10403094669) (lf 1026933971449659436) (lf 10403094669) (lf 10403094669)) (node (lf 127008023109831) (lf 140754334040102) (lf 127008023109831) (lf 127008023109831)) (lf 16175145189) (lf 3211601)) (node (node (lf 1026919682362613892) (lf 9298239977124063477814) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 62127843434513) (lf 1153011673955860492) (lf 62127843434513) (lf 62127843434513)) (lf 13577312605488510795824) (lf 3506559))) (node (node (node (lf 1812062219) (lf 113258758045774) (lf 1812062219) (lf 1812062219)) (node (lf 101716973740197) (lf 8486529217773582450784) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725718605909) (lf 999883785980477466) (lf 68725718605909) (lf 68725718605909)) (lf 2072827)) (node (node (lf 10256632912558071889926) (lf 1080989263820882020) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8523341883) (lf 1022418280549646358) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564941984) (lf 1153049059767681072) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211543)) (node (node (lf 14966595739) (lf 1026943867054456876) (lf 14966595739) (lf 14966595739)) (node (lf 13490512069) (lf 140752723574840) (lf 13490512069) (lf 13490512069)) (lf 1941731) (lf 3342681)) (node (node (lf 7046766631) (lf 8265123232001670463546) (lf 7046766631) (lf 7046766631)) (node (lf 51133264076869) (lf 1153012773601722382) (lf 51133264076869) (lf 51133264076869)) (lf 2007251) (lf 8926167084))))) (node (node (node (node (node (lf 90119) (lf 119855827861548) (lf 90119) (lf 90119)) (node (lf 7046832169) (lf 8486529196882861523002) (lf 7046832169) (lf 7046832169)) (node (lf 102762974726248130400632900) (lf 1153029266276384782) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023603)) (node (node (lf 7453250302387237781643) (lf 1008919575154917454) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025301) (lf 9371981940512506298464) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353243) (lf 792721500716531744) (lf 16980353243) (lf 16980353243)) (lf 14020088513050675347548)) (node (node (lf 12282159251) (lf 1144039658134208517) (lf 12282159251) (lf 12282159251)) (node (lf 140200551866551) (lf 1022438071759241238) (lf 140200551866551) (lf 140200551866551)) (node (lf 811075) (lf 8191246182614638837816) (lf 811075) (lf 811075)) (lf 3162395)) (node (node (lf 14966595727) (lf 1080989262411497516) (lf 14966595727) (lf 14966595727)) (node (lf 15638143177) (lf 1044959920871243838) (lf 15638143177) (lf 15638143177)) (lf 2056431) (lf 3490139))) (node (node (node (lf 106501) (lf 139647037456428) (lf 106501) (lf 106501)) (node (lf 1400971) (lf 9371909873022863589454) (lf 1400971) (lf 1400971)) (node (lf 122609976631447) (lf 6789122476433113088020) (lf 122609976631447) (lf 122609976631447)) (lf 2007269)) (node (node (lf 13892722831) (lf 125353386082388) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 1022407284762116108) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364418639) (lf 972865486348484640) (lf 69825364418639) (lf 69825364418639)) (lf 9445881521099734106302)) (node (node (lf 12416393367) (lf 837768490630152236) (lf 12416393367) (lf 12416393367)) (node (lf 401441) (lf 1022421579755667488) (lf 401441) (lf 401441)) (node (lf 9003074083391570215076) (lf 8560181070686570725444) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309863)) (node (node (lf 999903581216882830) (lf 8855364995867386429492) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 14832672909) (lf 140754334302278) (lf 14832672909) (lf 14832672909)) (lf 16175177957) (lf 3457383))) (node (node (node (lf 1630343) (lf 837769595309211702) (lf 1630343) (lf 1630343)) (node (lf 1071961176731369614) (lf 1035951066443415636) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 103971162662587912732344344) (lf 1153043560330412052) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17114783959)) (node (node (lf 10805715087) (lf 1135024762768031830) (lf 10805715087) (lf 10805715087)) (node (lf 11511025036863824265240) (lf 1022424877082640398) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14967038159) (lf 8560081975002093977638) (lf 14967038159) (lf 14967038159)) (lf 3416479)) (node (node (lf 12550627475) (lf 927843783054671916) (lf 12550627475) (lf 12550627475)) (node (lf 1026930679425286276) (lf 1022438072698765348) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243913) (lf 140753058463824) (lf 62129454243913) (lf 62129454243913)) (lf 3260741)) (node (node (lf 12013887651) (lf 8855274924974350483510) (lf 12013887651) (lf 12013887651)) (node (lf 100949364644899552838074382) (lf 140752723886174) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1974511) (lf 3375485))) (node (node (node (lf 1384581) (lf 1008908580172857402) (lf 1384581) (lf 1384581)) (node (lf 12282388643) (lf 9298194958719975735382) (lf 12282388643) (lf 12282388643)) (node (lf 104576584816600607743361050) (lf 8117459187627968741398) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1153056760913527000)) (node (node (lf 12013756563) (lf 1035951068658057312) (lf 12013756563) (lf 12013756563)) (node (lf 483381) (lf 124804502519828) (lf 483381) (lf 483381)) (node (lf 12986944728738600517664) (lf 1153022671488221232) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162383)) (node (node (lf 14832377997) (lf 123151745450028) (lf 14832377997) (lf 14832377997)) (node (lf 8486466157489704943750) (lf 1022435874480783408) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8855486620552901755048) (lf 3424597)) (node (node (lf 10847144912192706764806) (lf 8486430117691059191866) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12396716473473078722576) (lf 140746884251660) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 1085498367919587504) (lf 131950455947269)))) (node (node (node (node (lf 155659) (lf 126450682658821) (lf 155659) (lf 155659)) (node (lf 12416524455) (lf 9371981919621785370682) (lf 12416524455) (lf 12416524455)) (node (lf 52232775720983) (lf 999877188910710798) (lf 52232775720983) (lf 52232775720983)) (lf 1859795)) (node (node (lf 1206988890263601156) (lf 1080977169192976462) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9002839869819446395028) (lf 8855473108646722584676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980386013) (lf 7010591498306157215776) (lf 16980386013) (lf 16980386013)) (lf 1153060609606910172)) (node (node (lf 1677910037) (lf 1135033558256893957) (lf 1677910037) (lf 1677910037)) (node (lf 1564855) (lf 1022407285701640218) (lf 1564855) (lf 1564855)) (node (lf 1859747) (lf 882809985938522174) (lf 1859747) (lf 1859747)) (lf 3178785)) (node (node (lf 14966546583) (lf 1135033558256893996) (lf 14966546583) (lf 14966546583)) (node (lf 1663171) (lf 1022435875822960708) (lf 1663171) (lf 1663171)) (lf 1859755) (lf 3342687))) (node (node (node (lf 1155205) (lf 98961684070407) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 9371927887421373104206) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804116066455) (lf 7231862348601457147924) (lf 135804116066455) (lf 135804116066455)) (lf 16443547829)) (node (node (lf 1187857) (lf 138546787287045) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 1022425976460066828) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202833862875) (lf 1153042461624074272) (lf 140202833862875) (lf 140202833862875)) (lf 17249067261)) (node (node (lf 12416458905) (lf 1144013269854748716) (lf 12416458905) (lf 12416458905)) (node (lf 4765294659) (lf 1022435873407041568) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 999907975236288582) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408183)) (node (node (lf 1297089471455625232) (lf 9298122882434240004148) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 120959836651660) (lf 127558583386192) (lf 120959836651660) (lf 120959836651660)) (lf 1941733) (lf 3285391))) (node (node (node (lf 335889) (lf 1008906381149601846) (lf 335889) (lf 335889)) (node (lf 7583703085) (lf 1135033558256894036) (lf 7583703085) (lf 7583703085)) (node (lf 123709622509769) (lf 8560009908611962896406) (lf 123709622509769) (lf 123709622509769)) (lf 16577650871)) (node (node (lf 11879587985) (lf 1008926172224684122) (lf 11879587985) (lf 11879587985)) (node (lf 12416639129) (lf 1022438071222370318) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 855775194034716710) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 14698111123) (lf 1008908577555300396) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 1022418281623388198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960348811304) (lf 1153049062720471132) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3227975)) (node (node (lf 88255274414894044227608580) (lf 981884780365381686) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 999912930287337614) (lf 639588118269378572) (lf 999912930287337614) (lf 999912930287337614)) (lf 17114718415) (lf 3473789))) (node (node (node (lf 1646737) (lf 1035930177937129530) (lf 1646737) (lf 1646737)) (node (lf 6863008549520194945170) (lf 8486511200076538052698) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956933029675162) (lf 1153043560464629782) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153056760108089528)) (node (node (lf 10182836929063844724740) (lf 1135030260460388448) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8389091373) (lf 1044959918052671508) (lf 8389091373) (lf 8389091373)) (node (lf 123710025179297) (lf 1153025970023153712) (lf 123710025179297) (lf 123710025179297)) (lf 3326223)) (node (node (lf 120957017735316) (lf 139646433132588) (lf 120957017735316) (lf 120957017735316)) (node (lf 5973286983) (lf 140752723509296) (lf 5973286983) (lf 5973286983)) (lf 909411) (lf 3424599)) (node (node (lf 15503515811) (lf 1035930175722389562) (lf 15503515811) (lf 15503515811)) (node (lf 6107619411) (lf 1153003977508569102) (lf 6107619411) (lf 6107619411)) (lf 974965) (lf 100064618266668)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950321729580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 981897974504915022) (lf 15637749925) (lf 15637749925)) (node (lf 103367511432038939215151126) (lf 8191345238716696985614) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007157)) (node (node (lf 1187981) (lf 1135020364855738446) (lf 1187981) (lf 1187981)) (node (lf 31339772796967) (lf 9372026978707803340900) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332690034767) (lf 1153022670414479392) (lf 53332690034767) (lf 53332690034767)) (lf 14093884496544902529086)) (node (node (lf 2214797333) (lf 1135039056419192944) (lf 2214797333) (lf 2214797333)) (node (lf 516153) (lf 124804905173018) (lf 516153) (lf 516153)) (node (lf 107598678076773038304280612) (lf 990896377800818750) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178789)) (node (node (lf 12819030159) (lf 1144052852273938476) (lf 12819030159) (lf 12819030159)) (node (lf 14698537163) (lf 140752723673156) (lf 14698537163) (lf 14698537163)) (lf 9224444023323630321834) (lf 3375461))) (node (node (node (lf 1105927) (lf 1026919677798285319) (lf 1105927) (lf 1105927)) (node (lf 11879637135) (lf 9371972923417646891086) (lf 11879637135) (lf 11879637135)) (node (lf 9076770979996205891734) (lf 1153018271562596372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7986798679)) (node (node (lf 5435957263) (lf 139646903238740) (lf 5435957263) (lf 5435957263)) (node (lf 7010591510958326464662) (lf 140752723214348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321431) (lf 8560081973902582349860) (lf 15101321431) (lf 15101321431)) (lf 141304358904033)) (node (node (lf 1270046982567772170) (lf 963870381587218476) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 13624729795) (lf 140754333990944) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 8560289158177139441734) (lf 135805189808295) (lf 135805189808295)) (lf 3391803)) (node (node (lf 15100813465) (lf 9371972909123995729972) (lf 15100813465) (lf 15100813465)) (node (lf 129757137633420) (lf 1022439175700070488) (lf 129757137633420) (lf 129757137633420)) (lf 8523751535) (lf 3482023))) (node (node (node (lf 598057) (lf 1135007170581987382) (lf 598057) (lf 598057)) (node (lf 3691421747) (lf 1144052852273938516) (lf 3691421747) (lf 3691421747)) (node (lf 15101272265) (lf 6789194535126662774806) (lf 15101272265) (lf 15101272265)) (lf 17248985273)) (node (node (lf 1812127763) (lf 1035947770123173978) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 140754333843470) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 999890383050244134) (lf 53332690018385) (lf 53332690018385)) (lf 3293449)) (node (node (lf 10805797013) (lf 1135009369000722476) (lf 10805797013) (lf 10805797013)) (node (lf 118211393151171) (lf 1022435873809694758) (lf 118211393151171) (lf 118211393151171)) (lf 16175145191) (lf 3457359)) (node (node (lf 1026913085091496068) (lf 9298167919530025418806) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8781650092016033906830) (lf 6789122472035066576908) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129454063665) (lf 3408255))) (node (node (node (lf 7379454317793767374980) (lf 1135009369739460666) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 31339638464533) (lf 8486529214475047567450) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 8191210137324945391642) (lf 1810525) (lf 1810525)) (lf 1040507)) (node (node (lf 12147957909) (lf 1035953265466703877) (lf 12147957909) (lf 12147957909)) (node (lf 8389042221) (lf 1022407285433204758) (lf 8389042221) (lf 8389042221)) (node (lf 141302345441441) (lf 1153040263674527792) (lf 141302345441441) (lf 141302345441441)) (lf 3277077)) (node (node (lf 10805797015) (lf 1026940568519524396) (lf 10805797015) (lf 10805797015)) (node (lf 5973352521) (lf 1022424879901212728) (lf 5973352521) (lf 5973352521)) (lf 614443) (lf 3211609)) (node (node (lf 2751782949) (lf 8486466146488078221370) (lf 2751782949) (lf 2751782949)) (node (lf 14698569923) (lf 1153009475066789902) (lf 14698569923) (lf 14698569923)) (lf 2023669) (lf 113254932512773)))) (node (node (node (node (lf 1335443) (lf 138547391594540) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 8043744299713359953998) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 1153049057485979662) (lf 119311441748119) (lf 119311441748119)) (lf 7852564565)) (node (node (lf 1216014781417381894) (lf 119855827861588) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 30239992635415) (lf 9372081028500401651824) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701903) (lf 1153025968949411872) (lf 69825498701903) (lf 69825498701903)) (lf 141304358953183)) (node (node (lf 5972959257) (lf 1144052852273938437) (lf 5972959257) (lf 5972959257)) (node (lf 4228325409) (lf 1022407286104293408) (lf 4228325409) (lf 4228325409)) (node (lf 128108474179749) (lf 1153040264614051902) (lf 128108474179749) (lf 128108474179749)) (lf 3309861)) (node (node (lf 855771900466610318) (lf 9297996781644673400884) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 14832722117) (lf 1022438074980466758) (lf 14832722117) (lf 14832722117)) (lf 7584194605) (lf 3506533))) (node (node (node (lf 581639) (lf 1135006071070359604) (lf 581639) (lf 581639)) (node (lf 11476983951) (lf 1035947767908483156) (lf 11476983951) (lf 11476983951)) (node (lf 53332287348821) (lf 1153029266679037972) (lf 53332287348821) (lf 53332287348821)) (lf 2023655)) (node (node (lf 3288604689) (lf 1008923973335646294) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651826838) (lf 1022405085873045518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202699612375) (lf 1153025969217847332) (lf 140202699612375) (lf 140202699612375)) (lf 1157564759124345056)) (node (node (lf 1269907) (lf 1035927976698888236) (lf 1269907) (lf 1269907)) (node (lf 11953940559313576148996) (lf 1022424878559035428) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076843046387410583718) (lf 999920069864292432) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522881)) (node (node (lf 3422871587) (lf 9372026952319524274228) (lf 3422871587) (lf 3422871587)) (node (lf 52232238784527) (lf 1044959922884509788) (lf 52232238784527) (lf 52232238784527)) (lf 8523735119) (lf 3252619))) (node (node (node (lf 1384583) (lf 102263507550266) (lf 1384583) (lf 1384583)) (node (lf 12550840499) (lf 8486511197877514797142) (lf 12550840499) (lf 12550840499)) (node (lf 52233044189211) (lf 8560117995003019984918) (lf 52233044189211) (lf 52233044189211)) (lf 17248887001)) (node (node (lf 14161191059) (lf 1135026961791287386) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078618) (lf 1022418280415428628) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555800609) (lf 7305739412282139934768) (lf 53332555800609) (lf 53332555800609)) (lf 3244301)) (node (node (lf 14832328853) (lf 1035941170838618156) (lf 14832328853) (lf 14832328853)) (node (lf 7896134315035445444742) (lf 1022418282294476848) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15638241481) (lf 3244369)) (node (node (lf 1368103) (lf 9372080996614564446262) (lf 1368103) (lf 1368103)) (node (lf 62128917192721) (lf 792710505600253964) (lf 62128917192721) (lf 62128917192721)) (lf 13577312605488242360368) (lf 3539327))) (node (node (node (lf 9597722763) (lf 963883578881130574) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 8855464099248444571744) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725987057749) (lf 6493992592248802672672) (lf 68725987057749) (lf 68725987057749)) (lf 2089211)) (node (node (lf 10256777027746147745798) (lf 1080989263955099748) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8523341879) (lf 1022424877619511318) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564909216) (lf 855785089639366712) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227927)) (node (node (lf 10805764239) (lf 1080987063388209196) (lf 10805764239) (lf 10805764239)) (node (lf 14564270279) (lf 140754334187576) (lf 14564270279) (lf 14564270279)) (lf 2056429) (lf 3359067)) (node (node (lf 3288670245) (lf 8486484160886587736122) (lf 3288670245) (lf 3288670245)) (node (lf 64327672078421) (lf 1153018271159943182) (lf 64327672078421) (lf 64327672078421)) (lf 2007219) (lf 9060384812))))) (node (node (node (node (node (lf 155655) (lf 123154228576300) (lf 155655) (lf 155655)) (node (lf 7046897705) (lf 9298185936127558189114) (lf 7046897705) (lf 7046897705)) (node (lf 102762974708232082422267924) (lf 8117459183229922230286) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2056419)) (node (node (lf 1155085) (lf 1008919575289135182) (lf 1155085) (lf 1155085)) (node (lf 828761849185206420) (lf 9298240000213807661152) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1810651) (lf 8191147090228696973344) (lf 1810651) (lf 1810651)) (lf 9445872513900345131228)) (node (node (lf 14429642899) (lf 1144039658604183652) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 1044959918186889238) (lf 1564859) (lf 1564859)) (node (lf 1876195) (lf 999900278654894136) (lf 1876195) (lf 1876195)) (lf 3195163)) (node (node (lf 14966841505) (lf 1135032458745249836) (lf 14966841505) (lf 14966841505)) (node (lf 1663051) (lf 140754334236734) (lf 1663051) (lf 1663051)) (lf 1958091) (lf 3342685))) (node (node (node (lf 172037) (lf 819754097288069172) (lf 172037) (lf 172037)) (node (lf 12550758563) (lf 8265123242996786741326) (lf 12550758563) (lf 12550758563)) (node (lf 118211661586583) (lf 720657309608706068) (lf 118211661586583) (lf 118211661586583)) (lf 2007221)) (node (node (lf 1171595) (lf 126452897726548) (lf 1171595) (lf 1171595)) (node (lf 105015777091751) (lf 1022413881831981068) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913153249393756520526) (lf 999887084515360800) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 9445881521099733975230)) (node (node (lf 14563877015) (lf 927840484519739436) (lf 14563877015) (lf 14563877015)) (node (lf 3825606689) (lf 1022424878290599968) (lf 3825606689) (lf 3825606689)) (node (lf 1892455) (lf 140750642348100) (lf 1892455) (lf 1892455)) (lf 3375413)) (node (node (lf 1318945) (lf 9298086853637220974644) (lf 1318945) (lf 1318945)) (node (lf 15906414733) (lf 124809065988176) (lf 15906414733) (lf 15906414733)) (lf 16980517101) (lf 3260777))) (node (node (node (lf 204807) (lf 927841587856785462) (lf 204807) (lf 204807)) (node (lf 1071961176731336846) (lf 1080987063388209236) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 12691760790363645214744) (lf 1153049057888632852) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17114783927)) (node (node (lf 11879456911) (lf 1135024762902249558) (lf 11879456911) (lf 11879456911)) (node (lf 101717107974297) (lf 1022425976594284558) (lf 101717107974297) (lf 101717107974297)) (node (lf 17114587351) (lf 1153018272770555942) (lf 17114587351) (lf 17114587351)) (lf 3514795)) (node (node (lf 12550627467) (lf 102260219002924) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 1044959919126413348) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 1153042465382170712) (lf 62129454243881) (lf 62129454243881)) (lf 3293509)) (node (node (lf 55528894341157) (lf 9297996782744185028662) (lf 55528894341157) (lf 55528894341157)) (node (lf 113813078204559) (lf 140754334498910) (lf 113813078204559) (lf 113813078204559)) (lf 17114718439) (lf 3391869))) (node (node (node (lf 1646725) (lf 1026922976333217797) (lf 1646725) (lf 1646725)) (node (lf 12282388627) (lf 9298239994716249522262) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825607806998102042) (lf 8191246163922941165590) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1153056760913526968)) (node (node (lf 14161240211) (lf 1080987064797626464) (lf 14161240211) (lf 14161240211)) (node (lf 483373) (lf 1022435872601735188) (lf 483373) (lf 483373)) (node (lf 123710025212121) (lf 7305766433879904206896) (lf 123710025212121) (lf 123710025212121)) (lf 3211535)) (node (node (lf 14832279693) (lf 125351037141036) (lf 14832279693) (lf 14832279693)) (node (lf 1646665) (lf 1022438073504071728) (lf 1646665) (lf 1646665)) (lf 909421) (lf 3473749)) (node (node (lf 12282306727) (lf 8855364999165921312826) (lf 12282306727) (lf 12282306727)) (node (lf 1728595) (lf 8191020979543525720078) (lf 1728595) (lf 1728595)) (lf 1153054011731837104) (lf 138547525812229)))) (node (node (node (node (lf 286731) (lf 126452763508780) (lf 286731) (lf 286731)) (node (lf 15637749927) (lf 9298239979323086733370) (lf 15637749927) (lf 15637749927)) (node (lf 48934106488855) (lf 140747018469390) (lf 48934106488855) (lf 48934106488855)) (lf 1859763)) (node (node (lf 1206988890464952324) (lf 1080977169327194190) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1098977826827436180) (lf 9298194966416557129828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2072797) (lf 828750297735561248) (lf 2072797) (lf 2072797)) (lf 1139548161054703836)) (node (node (lf 2214797335) (lf 1135033558995271782) (lf 2214797335) (lf 2214797335)) (node (lf 17114325175) (lf 1022413882771505178) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 891817185193279550) (lf 1876069) (lf 1876069)) (lf 3211553)) (node (node (lf 12819062927) (lf 1144040757645852716) (lf 12819062927) (lf 12819062927)) (node (lf 1794251) (lf 1022438074846249028) (lf 1794251) (lf 1794251)) (lf 2056395) (lf 3375457))) (node (node (node (lf 1220741) (lf 981883683873701940) (lf 1220741) (lf 1220741)) (node (lf 3288702989) (lf 9298167932724164952142) (lf 3288702989) (lf 3288702989)) (node (lf 9076798002144061571270) (lf 7969732111551181389844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8523800679)) (node (node (lf 1140973581) (lf 138547391594580) (lf 1140973581) (lf 1140973581)) (node (lf 105015642742935) (lf 124803965648908) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321435) (lf 1153043561135718432) (lf 15101321435) (lf 15101321435)) (lf 141304359002353)) (node (node (lf 14563942553) (lf 837769590141796396) (lf 14563942553) (lf 14563942553)) (node (lf 97322144410151951708749891) (lf 1022438072430329888) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108203214782563297027211302) (lf 140750776565830) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424567)) (node (node (lf 1319065) (lf 8855446060660679245876) (lf 1319065) (lf 1319065)) (node (lf 129755929673868) (lf 17181728848) (lf 129755929673868) (lf 129755929673868)) (lf 2072813) (lf 3375473))) (node (node (node (lf 598033) (lf 1035927978913873974) (lf 598033) (lf 598033)) (node (lf 16174686353) (lf 1144040757645852756) (lf 16174686353) (lf 16174686353)) (node (lf 15101272279) (lf 1153009475603660822) (lf 15101272279) (lf 15101272279)) (lf 17249001689)) (node (node (lf 1204243) (lf 1008926172358901850) (lf 1204243) (lf 1204243)) (node (lf 12416622761) (lf 1022439170734014478) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051161) (lf 8191210143922015158310) (lf 53332690051161) (lf 53332690051161)) (lf 3211529)) (node (node (lf 12550627467) (lf 1026922976333217836) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768226848774) (lf 1022424878693253158) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282160193960214593576) (lf 1153049062854688862) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3260743)) (node (node (lf 125906229436579) (lf 1080963973643927606) (lf 125906229436579) (lf 125906229436579)) (node (lf 1071970524325265550) (lf 1152999579327774732) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2089199) (lf 3506557))) (node (node (node (lf 1384601) (lf 1080966174210916410) (lf 1384601) (lf 1384601)) (node (lf 1482805) (lf 8855446081551400173658) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029609626) (lf 6493974574551758274586) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1153055660596461752)) (node (node (lf 10182981044251920580612) (lf 1144037459110920197) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 434221) (lf 140752723279892) (lf 434221) (lf 434221)) (node (lf 141302345490593) (lf 1153029268558086192) (lf 141302345490593) (lf 141302345490593)) (lf 3178773)) (node (node (lf 120957017735308) (lf 1135024762163740716) (lf 120957017735308) (lf 120957017735308)) (node (lf 7047028807) (lf 140749300523056) (lf 7047028807) (lf 7047028807)) (lf 909387) (lf 3473751)) (node (node (lf 15503646887) (lf 1135009369000935482) (lf 15503646887) (lf 15503646887)) (node (lf 14698602707) (lf 1153006176531857422) (lf 14698602707) (lf 14698602707)) (lf 958547) (lf 102258474057733)))) (node (node (node (node (lf 1204359) (lf 131948911886343) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 1035941170838667342) (lf 12416589993) (lf 12416589993)) (node (lf 103367511432038389123694614) (lf 1153042460416114702) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8389566565)) (node (node (lf 1171471) (lf 1144027564110495822) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 9372081021903331885156) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825498701915) (lf 855771895499833376) (lf 69825498701915) (lf 69825498701915)) (lf 14093884496544902398014)) (node (node (lf 3825410069) (lf 1135039056553410672) (lf 3825410069) (lf 3825410069)) (node (lf 516145) (lf 1022435873004388378) (lf 516145) (lf 516145)) (node (lf 107598382910851810972958756) (lf 1044939574134571070) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3195173)) (node (node (lf 14966513807) (lf 7600896326860307644468) (lf 14966513807) (lf 14966513807)) (node (lf 13893197963) (lf 140754334285892) (lf 13893197963) (lf 13893197963)) (lf 1941613) (lf 3391845))) (node (node (node (lf 122887) (lf 1026919680147488820) (lf 122887) (lf 122887)) (node (lf 16040468647) (lf 9298194954321929224270) (lf 16040468647) (lf 16040468647)) (node (lf 9076798002144061472918) (lf 7010591491709087449108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7986798647)) (node (node (lf 2214731789) (lf 139647037456468) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 140754333827084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862863) (lf 1153018272636338212) (lf 140202833862863) (lf 140202833862863)) (lf 17249050865)) (node (node (lf 1270064574753816586) (lf 981884780365135916) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 14161600707) (lf 1022408385884373028) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 1153043563685855302) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506491)) (node (node (lf 15100813457) (lf 8855473082258443518004) (lf 15100813457) (lf 15100813457)) (node (lf 1695823) (lf 1044959922616074328) (lf 1695823) (lf 1695823)) (lf 7584211023) (lf 3391859))) (node (node (node (lf 79791760605869320014184452) (lf 1135007170716205110) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959857203) (lf 8265123247394833252438) (lf 3959857203) (lf 3959857203)) (node (lf 15101272217) (lf 7010555464011580047382) (lf 15101272217) (lf 15101272217)) (lf 16443580633)) (node (node (lf 10134659219) (lf 1080983766262743130) (lf 10134659219) (lf 10134659219)) (node (lf 4228341787) (lf 1022401787740766228) (lf 4228341787) (lf 4228341787)) (node (lf 53332690018337) (lf 8191345251910836518950) (lf 53332690018337) (lf 53332690018337)) (lf 3326217)) (node (node (lf 10805797005) (lf 1144016568389681196) (lf 10805797005) (lf 10805797005)) (node (lf 127007486173379) (lf 1044959919260631078) (lf 127007486173379) (lf 127007486173379)) (lf 15638257865) (lf 3490127)) (node (node (lf 8412526037914533249156) (lf 9298194941127789690934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 62128917192783) (lf 720652911562194956) (lf 62128917192783) (lf 62128917192783)) (lf 13577312605488510992464) (lf 3441023))) (node (node (node (lf 1006739467) (lf 1144016568860000314) (lf 1006739467) (lf 1006739467)) (node (lf 3557072917) (lf 9298194960918998990938) (lf 3557072917) (lf 3557072917)) (node (lf 53332555817045) (lf 1153025968546758682) (lf 53332555817045) (lf 53332555817045)) (lf 1007707)) (node (node (lf 810731505810817156) (lf 1035953265466703879) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564735) (lf 1022408384944848918) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 1153042462697816112) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3326229)) (node (node (lf 10805797007) (lf 1035947767908483116) (lf 10805797007) (lf 10805797007)) (node (lf 7047094345) (lf 124806918438968) (lf 7047094345) (lf 7047094345)) (lf 109412288176133264657432618) (lf 3227993)) (node (node (lf 3288670247) (lf 8855401027962940342330) (lf 3288670247) (lf 3288670247)) (node (lf 14698569875) (lf 1153011674090078222) (lf 14698569875) (lf 14698569875)) (lf 2056437) (lf 113258757996588)))) (node (node (node (node (lf 1597587) (lf 138547525812268) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 8265105228598277226574) (lf 3959791659) (lf 3959791659)) (node (lf 122610110881991) (lf 5903633724897170210836) (lf 122610110881991) (lf 122610110881991)) (lf 7852564533)) (node (node (lf 1216014781350232070) (lf 123154362794068) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 34638307581975) (lf 1022395190134030348) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909938767) (lf 891800692518862880) (lf 52232909938767) (lf 52232909938767)) (lf 141304358887647)) (node (node (lf 5973155865) (lf 1144052852743716988) (lf 5973155865) (lf 5973155865)) (node (lf 4228259873) (lf 1022408385615937568) (lf 4228259873) (lf 4228259873)) (node (lf 9003074085041039229124) (lf 8191345265104976052286) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162407)) (node (node (lf 999887088542466190) (lf 9371783757939645825076) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 13624713357) (lf 1022439174492110918) (lf 13624713357) (lf 13624713357)) (lf 8389501029) (lf 3359079))) (node (node (node (lf 1171591) (lf 1135006071204577332) (lf 1171591) (lf 1171591)) (node (lf 855780697633505422) (lf 1080983764853276756) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 48934106603545) (lf 8191246162823429537812) (lf 48934106603545) (lf 48934106603545)) (lf 2023639)) (node (node (lf 5436088337) (lf 1035945571099918422) (lf 5436088337) (lf 5436088337)) (node (lf 9076653868811560468630) (lf 1022407284896333838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967070935) (lf 7969876235535350530084) (lf 14967070935) (lf 14967070935)) (lf 3187075)) (node (node (lf 1269899) (lf 1080963973643681836) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 1022425978070679588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 140752253059152) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567)) (node (node (lf 11208532131) (lf 9372080995515052818484) (lf 11208532131) (lf 11208532131)) (node (lf 52232104501263) (lf 140752723869788) (lf 52232104501263) (lf 52232104501263)) (lf 16175194343) (lf 3449251))) (node (node (node (lf 1646727) (lf 102263641767994) (lf 1646727) (lf 1646727)) (node (lf 12148170915) (lf 9298167937122211463254) (lf 12148170915) (lf 12148170915)) (node (lf 104576584825608357357961290) (lf 855766397941694486) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 17248886969)) (node (node (lf 10403111059) (lf 1135026961925505114) (lf 10403111059) (lf 10403111059)) (node (lf 1126004372998013082) (lf 1022421578950361108) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332555735073) (lf 828759093828583472) (lf 53332555735073) (lf 53332555735073)) (lf 3260685)) (node (node (lf 14832328845) (lf 1135020364117164076) (lf 14832328845) (lf 14832328845)) (node (lf 8486430125394151096454) (lf 1022424879364341808) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638241449) (lf 3260753)) (node (node (lf 10846928731713944436742) (lf 8043708259921224646714) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12396644407632502259728) (lf 1153018271025725452) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 13577312604388730732592) (lf 9060057093))) (node (node (node (lf 10403029131) (lf 963883579015348302) (lf 10403029131) (lf 10403029131)) (node (lf 99517816152213) (lf 9298185957018279116896) (lf 99517816152213) (lf 99517816152213)) (node (lf 12839492374438441861204) (lf 6789194540624220913696) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2056411)) (node (node (lf 84023517546404981246148614) (lf 1135032458745249797) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823216705591) (lf 1022425977131155478) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214430691488) (lf 8191210153817619808312) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3277079)) (node (node (lf 12819112087) (lf 1135030259721961516) (lf 12819112087) (lf 12819112087)) (node (lf 15638012103) (lf 1022424880303865918) (lf 15638012103) (lf 15638012103)) (lf 1941707) (lf 3391835)) (node (node (lf 3825541157) (lf 9298140900131284402234) (lf 3825541157) (lf 3825541157)) (node (lf 51133264076821) (lf 1153022669206519822) (lf 51133264076821) (lf 51133264076821)) (lf 2056439) (lf 117656804573228))))) (node (node (node (node (node (lf 286727) (lf 123154362794028) (lf 286727) (lf 286727)) (node (lf 11342766245) (lf 8855473085556978401338) (lf 11342766245) (lf 11342766245)) (node (lf 102762974726246480931749908) (lf 1153030365788028942) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056403)) (node (node (lf 9887652990688889487364) (lf 1026933971449659397) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1098979476296319140) (lf 9372026976508780085344) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16980353243) (lf 8560081971703559094304) (lf 16980353243) (lf 16980353243)) (lf 1153060609606975724)) (node (node (lf 14429905047) (lf 1144039658738401380) (lf 14429905047) (lf 14429905047)) (node (lf 17114325179) (lf 140754333909014) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 1044936275599687736) (lf 1892579) (lf 1892579)) (lf 3244315)) (node (node (lf 10403111055) (lf 1144039658134208556) (lf 10403111055) (lf 10403111055)) (node (lf 6107553867) (lf 1022425980218163268) (lf 6107553867) (lf 6107553867)) (lf 1958059) (lf 3244383))) (node (node (node (lf 303109) (lf 927840488345157684) (lf 303109) (lf 303109)) (node (lf 12550758539) (lf 8412697195586731589710) (lf 12550758539) (lf 12550758539)) (node (lf 122609976533143) (lf 8560009907512451268628) (lf 122609976533143) (lf 122609976533143)) (lf 16980549861)) (node (node (lf 13892706443) (lf 131948912214021) (lf 13892706443) (lf 13892706443)) (node (lf 105015777091735) (lf 1022418279878557708) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195735) (lf 140748226428960) (lf 123710025195735) (lf 123710025195735)) (lf 9445881521099197104318)) (node (node (lf 12416393365) (lf 1026919677798285356) (lf 12416393365) (lf 12416393365)) (node (lf 1441185969377509408) (lf 1022425977802244128) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 57731273252903) (lf 1153049061109858372) (lf 57731273252903) (lf 57731273252903)) (lf 3424565)) (node (node (lf 6509830169) (lf 1144013269855010868) (lf 6509830169) (lf 6509830169)) (node (lf 15906611341) (lf 124809334456400) (lf 15906611341) (lf 15906611341)) (lf 1974509) (lf 3309929))) (node (node (node (lf 598023) (lf 963870384875814966) (lf 598023) (lf 598023)) (node (lf 1071961176328683662) (lf 1135030259721961556) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 12691792317210438467608) (lf 6493974572352735019030) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 16577781975)) (node (node (lf 10805715085) (lf 1144031962022789206) (lf 10805715085) (lf 10805715085)) (node (lf 12416639157) (lf 124804099866638) (lf 12416639157) (lf 12416639157)) (node (lf 17114587343) (lf 828753596270444582) (lf 17114587343) (lf 17114587343)) (lf 3547567)) (node (node (lf 14698373275) (lf 963872580610506796) (lf 14698373275) (lf 14698373275)) (node (lf 56630687948871) (lf 140752723410980) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227497) (lf 1153043564893814872) (lf 62129454227497) (lf 62129454227497)) (lf 3342661)) (node (node (lf 88253503491431971867082756) (lf 8855364996966898057270) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 122609439662223) (lf 140753059471464) (lf 122609439662223) (lf 122609439662223)) (lf 16040911055) (lf 3416479))) (node (node (node (lf 1253521) (lf 1026922978682372154) (lf 1253521) (lf 1253521)) (node (lf 12550824099) (lf 9372081014206750490710) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 999881586957221910) (lf 122610245066907) (lf 122610245066907)) (lf 1153056760913395896)) (node (node (lf 7748434236364146507923) (lf 1080987064931844192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1024059) (lf 1022438071625023508) (lf 1024059) (lf 1024059)) (node (lf 141302345490653) (lf 855780691592855600) (lf 141302345490653) (lf 141302345490653)) (lf 3244303)) (node (node (lf 87971266199692) (lf 126450682986540) (lf 87971266199692) (lf 87971266199692)) (node (lf 4899528773) (lf 1044959919931719728) (lf 4899528773) (lf 4899528773)) (lf 893003) (lf 3490133)) (node (node (lf 15503532199) (lf 9298086856935755857978) (lf 15503532199) (lf 15503532199)) (node (lf 5839167571) (lf 1153002877996924942) (lf 5839167571) (lf 5839167571)) (lf 1153054011731804336) (lf 98964972404780)))) (node (node (node (node (lf 548875) (lf 126452897726508) (lf 548875) (lf 548875)) (node (lf 11879653541) (lf 9372026955618059157562) (lf 11879653541) (lf 11879653541)) (node (lf 52232641372183) (lf 8191327224318187470862) (lf 52232641372183) (lf 52232641372183)) (lf 1728691)) (node (node (lf 9731940491) (lf 1135020364117164037) (lf 9731940491) (lf 9731940491)) (node (lf 1098979476296204436) (lf 9371981942711529554020) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1826911) (lf 8191183119025716002848) (lf 1826911) (lf 1826911)) (lf 2089087)) (node (node (lf 3825410071) (lf 1144040758250029158) (lf 3825410071) (lf 3825410071)) (node (lf 17114325175) (lf 1022424877887946778) (lf 17114325175) (lf 17114325175)) (node (lf 57731139018789) (lf 8117459209618201296958) (lf 57731139018789) (lf 57731139018789)) (lf 3244321)) (node (node (lf 14966546575) (lf 1135039055815114796) (lf 14966546575) (lf 14966546575)) (node (lf 1663115) (lf 1022439174357893188) (lf 1663115) (lf 1663115)) (lf 2056363) (lf 3408225))) (node (node (node (lf 1351813) (lf 1008905281637974068) (lf 1351813) (lf 1351813)) (node (lf 3020201997) (lf 9371954909019137376334) (lf 3020201997) (lf 3020201997)) (node (lf 8191327264458147414166) (lf 6789194534027151147028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8523800663)) (node (node (lf 2214731791) (lf 138547525812308) (lf 2214731791) (lf 2214731791)) (node (lf 135802505322647) (lf 1022435872064864268) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025162959) (lf 6789194542823244169252) (lf 123710025162959) (lf 123710025162959)) (lf 17249067249)) (node (node (lf 14564139161) (lf 927841584031383596) (lf 14564139161) (lf 14564139161)) (node (lf 13356277955) (lf 1044959918857977888) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 8191327255104513048646) (lf 128108608413863) (lf 128108608413863)) (lf 3178809)) (node (node (lf 1319057) (lf 9371954894725486215220) (lf 1319057) (lf 1319057)) (node (lf 129757137682572) (lf 17181925456) (lf 129757137682572) (lf 129757137682572)) (lf 1957999) (lf 3408241))) (node (node (node (lf 335897) (lf 1080963975187660854) (lf 335897) (lf 335897)) (node (lf 131953274978448) (lf 1135039055815114836) (lf 131953274978448) (lf 131953274978448)) (node (lf 14564384969) (lf 7305658333195195957270) (lf 14564384969) (lf 14564384969)) (lf 16577667257)) (node (node (lf 1543675923) (lf 1026940570734198874) (lf 1543675923) (lf 1543675923)) (node (lf 12416622745) (lf 1044959917650018318) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051153) (lf 1153025969352065062) (lf 53332690051153) (lf 53332690051153)) (lf 3227913)) (node (node (lf 14698111115) (lf 1035930175722176556) (lf 14698111115) (lf 14698111115)) (node (lf 127007083520195) (lf 1022425978204897318) (lf 127007083520195) (lf 127007083520195)) (lf 132506789404901) (lf 3342663)) (node (node (lf 125906229469349) (lf 8855401025763917086774) (lf 125906229469349) (lf 125906229469349)) (node (lf 1071978770998050958) (lf 6493947545257412608012) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1958095) (lf 3359103))) (node (node (node (lf 1646745) (lf 1135009369000722437) (lf 1646745) (lf 1646745)) (node (lf 3825639461) (lf 9298167939321234718810) (lf 3825639461) (lf 3825639461)) (node (lf 9224362949183415074970) (lf 6493992588950267789338) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2056315)) (node (node (lf 83418980840614172431630340) (lf 1144037459580928096) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1024053) (lf 140754333892628) (lf 1024053) (lf 1024053)) (node (lf 141302345474265) (lf 1153030368069730352) (lf 141302345474265) (lf 141302345474265)) (lf 3195157)) (node (node (lf 120956615032972) (lf 1144031961552699436) (lf 120956615032972) (lf 120956615032972)) (node (lf 5436416069) (lf 140754334122032) (lf 5436416069) (lf 5436416069)) (lf 909355) (lf 3490135)) (node (node (lf 8486322021408760414342) (lf 8043744288718243676218) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430134467) (lf 6493974567954688507918) (lf 14430134467) (lf 14430134467)) (lf 974931) (lf 102263507337260)))) (node (node (node (node (lf 1335431) (lf 131950455947308) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 1080977167783460942) (lf 15637815465) (lf 15637815465)) (node (lf 122610110882003) (lf 8560289127390813863950) (lf 122610110882003) (lf 122610110882003)) (lf 8389566549)) (node (node (lf 1215980696489771014) (lf 117653516222469) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 34638441930775) (lf 9298240003512342544486) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690001999) (lf 8191210140623480274976) (lf 53332690001999) (lf 53332690001999)) (lf 14093884496544365527102)) (node (node (lf 5972893717) (lf 1144046255673950320) (lf 5972893717) (lf 5972893717)) (node (lf 516129) (lf 1044959918455324698) (lf 516129) (lf 516129)) (node (lf 107598678058756990325784612) (lf 140750239694910) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3227941)) (node (node (lf 14966841495) (lf 8412553066105004310580) (lf 14966841495) (lf 14966841495)) (node (lf 14698504387) (lf 124807857963078) (lf 14698504387) (lf 14698504387)) (lf 7584194661) (lf 3424613))) (node (node (node (lf 188423) (lf 1035926879402246196) (lf 188423) (lf 188423)) (node (lf 12819243151) (lf 9298239990318203011150) (lf 12819243151) (lf 12819243151)) (node (lf 9076798001593970114710) (lf 8560117993903508357140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986667575)) (node (node (lf 3288473613) (lf 981902375437156438) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 1022398488803180558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321423) (lf 8560118002699601379364) (lf 15101321423) (lf 15101321423)) (lf 17249050849)) (node (node (lf 1270064576834265106) (lf 1008906378532012076) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1613893) (lf 1022413883442593828) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 999917870841004112) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522875)) (node (node (lf 1335331) (lf 9298194940028278063156) (lf 1335331) (lf 1335331)) (node (lf 52232238784583) (lf 140752723837016) (lf 52232238784583) (lf 52232238784583)) (lf 8523735143) (lf 3424627))) (node (node (node (lf 1187975) (lf 1144014369970962486) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 9298140915524447191126) (lf 3959873587) (lf 3959873587)) (node (lf 1008925627905540248) (lf 1153018271696814102) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 16443580601)) (node (node (lf 10403094675) (lf 1080983766396960858) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124557991190806554) (lf 1022405086275698708) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332689952801) (lf 1153043561538371622) (lf 53332689952801) (lf 53332689952801)) (lf 3178765)) (node (node (lf 14832378011) (lf 981897974504865836) (lf 14832378011) (lf 14832378011)) (node (lf 127008023044291) (lf 140752723427366) (lf 127008023044291) (lf 127008023044291)) (lf 15638257833) (lf 3178833)) (node (node (lf 1026919682161262724) (lf 9371981917422762115126) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 53331750412305) (lf 1153009474932572172) (lf 53331750412305) (lf 53331750412305)) (lf 13577312605488510992432) (lf 3473791))) (node (node (node (lf 1812045835) (lf 1144016568994218042) (lf 1812045835) (lf 1812045835)) (node (lf 93091568007182266614972436) (lf 9298239996915272777818) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725987057755) (lf 8117459189826991996954) (lf 68725987057755) (lf 68725987057755)) (lf 1007675)) (node (node (lf 1237015) (lf 1080989262411497477) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 1022413882503069718) (lf 4228341815) (lf 4228341815)) (node (lf 1013431976714764448) (lf 1153043562209460272) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162391)) (node (node (lf 12819112091) (lf 1135026961187029036) (lf 12819112091) (lf 12819112091)) (node (lf 7047159881) (lf 1044959920468590648) (lf 7047159881) (lf 7047159881)) (lf 1958125) (lf 3277145)) (node (node (lf 3825541159) (lf 9298122885732774887482) (lf 3825541159) (lf 3825541159)) (node (lf 981902380672499858) (lf 8191102044336818536462) (lf 981902380672499858) (lf 981902380672499858)) (lf 2007267) (lf 5637505029)))) (node (node (node (node (lf 1597603) (lf 139646432804869) (lf 1597603) (lf 1597603)) (node (lf 1400995) (lf 8855401038958056620110) (lf 1400995) (lf 1400995)) (node (lf 119311441649815) (lf 6789077440436839301140) (lf 119311441649815) (lf 119311441649815)) (lf 7852433461)) (node (node (lf 1187983) (lf 125351037140997) (lf 1187983) (lf 1187983)) (node (lf 93696104730989123407855654) (lf 1022398488668962828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825364451415) (lf 7969885240535582031904) (lf 69825364451415) (lf 69825364451415)) (lf 141304358756543)) (node (node (lf 10268893333) (lf 1144052852273938439) (lf 10268893333) (lf 10268893333)) (node (lf 466993) (lf 1022413883174158368) (lf 466993) (lf 466993)) (node (lf 9003074085041039229092) (lf 1153042463637340222) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211559)) (node (node (lf 999903581619568782) (lf 8043708256622689763380) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 14832722061) (lf 1044959921408114758) (lf 14832722061) (lf 14832722061)) (lf 7315693613) (lf 3408231))) (node (node (node (lf 1237127) (lf 1144013270325116980) (lf 1237127) (lf 1237127)) (node (lf 1071961176731369638) (lf 1144034160575987796) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53332287348809) (lf 999880487445594132) (lf 53332287348809) (lf 53332287348809)) (lf 2023607)) (node (node (lf 5436219409) (lf 1080981567373705302) (lf 5436219409) (lf 5436219409)) (node (lf 1515577) (lf 1022413881966198798) (lf 1515577) (lf 1515577)) (node (lf 14967070927) (lf 8117540260117842952228) (lf 14967070927) (lf 14967070927)) (lf 3195139)) (node (node (lf 1532059) (lf 1135007169977434156) (lf 1532059) (lf 1532059)) (node (lf 15369543875) (lf 124805576261668) (lf 15369543875) (lf 15369543875)) (node (lf 1908841) (lf 1044957166320730192) (lf 1908841) (lf 1908841)) (lf 3457347)) (node (node (lf 12013838499) (lf 8412553067204515938358) (lf 12013838499) (lf 12013838499)) (node (lf 100949364644900102929465414) (lf 140754334482524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114734831) (lf 3187075))) (node (node (node (lf 1187973) (lf 963872583899070522) (lf 1187973) (lf 1187973)) (node (lf 12148170899) (lf 9371954913417183887446) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825608357357961242) (lf 8191210135125922136086) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17248755897)) (node (node (lf 12013723795) (lf 1144034161046044762) (lf 12013723795) (lf 12013723795)) (node (lf 1126002723126591642) (lf 1022424877485293588) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332287299617) (lf 8191183127821809025072) (lf 53332287299617) (lf 53332287299617)) (lf 3293453)) (node (node (lf 10805747853) (lf 1144027563506122796) (lf 10805747853) (lf 10805747853)) (node (lf 8486466154191170060422) (lf 1022425978875985968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175145161) (lf 3342673)) (node (node (lf 10847144904496058220550) (lf 8265069188806141919290) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12396716465226540187664) (lf 7010591487311040937996) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 141303419314353) (lf 98965106622469))) (node (node (node (lf 10403045515) (lf 981897977390645326) (lf 10403045515) (lf 10403045515)) (node (lf 101716973625493) (lf 9371972933313251541088) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305051) (lf 7010555469509138186272) (lf 15101305051) (lf 15101305051)) (lf 2056379)) (node (node (lf 10256777044238889312262) (lf 1135032459349426276) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819325111) (lf 124804636737558) (lf 12819325111) (lf 12819325111)) (node (lf 827491) (lf 8560145035292481929272) (lf 827491) (lf 827491)) (lf 3293463)) (node (node (lf 14966595735) (lf 1144037459110920236) (lf 14966595735) (lf 14966595735)) (node (lf 14564270277) (lf 124807321092158) (lf 14564270277) (lf 14564270277)) (lf 1941675) (lf 3440987)) (node (node (lf 7046766629) (lf 8486511182484352008250) (lf 7046766629) (lf 7046766629)) (node (lf 48933972254741) (lf 8117423154432903200782) (lf 48933972254741) (lf 48933972254741)) (lf 2023651) (lf 119852807585797))))))
set_option maxRecDepth 524288 in
private def p22762 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126c50d44fb8b0613ec2f2413982721b624e9c03d008209024dbc2f713b51cb63de872c8f6f1ef43db85f093571c2c337c7bf0dc5163e3ba852b8f761c3a27dce0b0aa614fc70c8e1f0bfa17d429586671c0a163c167812b02460b2c33f87a309f619ba3d1c2f905f6271227dcb85046e13ea337c67f14120b8c4db44fb89fe19bc30385fd0b1a160c33f89ab13a613ec3d149ab8c5a16dc21989ab0861274e31685b7079e0f344d5c48f068a1a646e085288f4719fc4fb82e3135513ee31685b709f61a643eb87b30f46355c4f382e512b913ee2478499094613ec516458f8ac2154c2fe85f50cce381429f84ff0cfa19bc303858d0b0609342c780731b0e0bd411b803f121a10cc1e685b70c5a274c70188c48a5714ac7024da98c6610446d485289c0b19ec33f8a5d9422288617289928a57382c2a985610a7e386427f8e1f0cfa16342c1852b08aa11344e98a2114ba18bc337858d0b0619fc01e804310e6243417c83cd0b6e380e34c8e031125297603980c9178a13941d74a478f821b62510c8c51c09274e24789d3093e12844628a2100e603141e749d3891e237452b8073094603141e78a288a5719f429588dd1c2d14ae70586610aa6158429f8e1909fe387c33786090bfa19fc7038a01150216dc3168e2d08a2049452e8a47093e0fac30d82f90d321f5c3ea87b30f7a1e8c3db852b0be2076c12b82b913a538b64758e049c0f382c2a9867f0b0616342fe86090cde19847038e179c3e382c2b08e2b0cc2385c5bd4e2b825a38a606580729c4f02a41e64e07892a00fc01e8041008621cc48682b9079a16dc316885511260bf41c386990fa61f1c3be8e07115d38662c18e191c4b15642f04e2385e2388617387f09c3f160c70ec55f0bc1386633f8e1905e2386e173894c9c3319fc50282e51309385e1908b32932f0bbc173899691a31b643e086f8919f234446780728da31b4407687ab0de5367602a8d9d0eed385602a83e31c2338443674e1387c61dd4708c7bb0eb5383e2c68e0d806200ac1d64e0b8b0617822c7c58f0b06362c0398e09807a091a38bc7bb0e2d381e1f4847508b9381612680729c071f5c6fc8d569c0304bc0394dff9aba185c2b386829bfb09a41338dc49bf719ec32085c50d451dae33b82fd0bd91d563de876a8e7b1e443aa47378e7a1cda6fcc7b30f4537de1ac85349beb1e3c2714df387d6124422e4df1868e2e826f7c7c70f1d36ae2808daa9bdb18b42db86909b8f1624305846e9aaf0d1c2944d55870201ca16fc67f1aaa0b7c6ab826704d2371a381c7bf0e0537ae6ce80549aab19fc2c88225044e35526f4c5a70bc11ea62d986908aeb1ea42ba4de78b7e1a826f2c6430d4111ae33f8481028e11b423585910c1e0b82361c6c30f89378e11085929bc302a41e74ddf827e37626eec7d10ef51a5e33986968f9f0d6464f46c98b761a5a2f6c6310d29118633887cf0fa61b2436187c30efa118422f85670bda1a0a6edc48d075d376633f826106020b6a6ebc67f06121aa26eac67f060a0b826e9c64b020e0af221ac77b0d921eb42ec442f886a18042174391872a0e4401046938ce618b42db86928a5b14042964dd18a0e171c1ac86470a79373e18686a28f0712cc27d46c58d8a1e0a6e6c4a10ce6372c34187c30d921dec3e78d689b9712841c385bb0ce617ac2f686911af211726e4c7c70ef9371e1cc8397004137161c7838b004135e66bc877c9b87092c2eb4dc18f421f526dfc5090a1600826dec3d51a2d36ee1f684bd08e136e631784a30d211af635e86e3013136de6ac87ac9b6b16cc6d9c6730d2536c612585d89b5f192c08382b69b47368c3e74dad8c1e10da3d0c7bd0f4136ae1a3852c9b531e8c3d9876c9b4f0f9c20846918ce61a426d2c77b1b471f443e14da18b9207ba6cfc0d501e936763d586d09b37099430880e1056d3666197835c9b2f00bc10381bd03a90a3e15382d0850b0a142fd828e9b2b1bbc09cc7c10e1904de1f6846a81b704e4005813681b3036c06c86109aa7096c16c4ca384b20ada64fc6491aa5327664e8c9f06d2328a6c9cd9318fa08146434d938402080c648446781ca119c1fb4c9d86d60dcc64e4d91805a049c0394d898a5e0df46c44d8f837a074a6c6c62505110cce021833307120d6a6c4c0411b11362e020820b00e536260f7801f06bd361e021837d00e536161688d838c4a0a326c0c15f05191c563e087149aff081c02081bd03dd00060078003000201541a486cb0e931efc3a44d7d8cf216a4313868680cf019c22b4d7b868a053e1f3843b0821052e0a5814f0041358e33982570c620b5c6b186929acf359c2704d798d861f4a6bbc1070345358627f861d0b3e35826bac107086135ce12d828c9ae319e4246868c9ad710ec27049899ad626224daca97091a26d26b7c5050a3935b637d87bb0dcd35ae39d82f1152d35a633985bb070e1a442f7845c8e77123433c85ad0c421a32363c6c70e75359e6ac878c936b26d44c44d65867e00826b1c7d30e671f1c3994d61838a14626afc6730ef61df436486c30f861f4c34185650d21357633a83e908f211726adc32f06f2188c1a14d598fa21f3a4dac2e505da0bc450389b5152e19fc12d86290d1a15fc09f82de9aaf11bc30782de9aab11bc1f983f50041354e28385c903da14f26a8c6450d51353e033806d049d) (ReplayFast.packedGroup 6 0x1e7601b8a228f2f19ec3cb4607842a181a3cac6751be50a3e091828e8bdb19cc2f64467882e119a3c8c0c9049d144627f851081d7009407545298a0214a20e4c0270391071e01381c6867700a419d433980520ce219ec0290679022e011808a810f008c043408980460222046c023011903f601b80fc81f700dc07d40ff806e03fa07cc03701f103be01280ee812f00d404b4099806a026204ec0350139077e01c81de83c300e40f041dd807207720e5c0270395078e01c81e281db0094076434b80760d2a1a4c03b06910d3601d834c8d2b19cc34a478b8f8e1e523c4c7d10f39004e3d580128e871eac3a147198f561c6236ec7ab0db91e163d587a48dd31eac374475d8f561d723a6c7ab0e991c863dd87208df71eec37d46f18f761bc23a5c7bb0e951dbe3c8876e8ecf1e443b345758f6615d2196c7b306591de63d987b08e4f1ef439347638f7a1d8a39cc7390f151d7e39c87848e8f1ce43a3474f8e721de23a0c7390ebd1cfe39c874e8e471e243d3471d8f121c8a38dc7890e351afe3e086be8e0b1f043a046d58f821c12369c7bf0e3917c63dc85f0865b1cfc19640558daa0152366c6d300a91b2e36680548d831b2c02a40138d82004a35fc6bf00251df63e987c70efa1192364c6730d910b5e33b82d68d0719c434146998ce61a62232c67508c9117633a845c88bf19d422f44638cea118a289c4ff0a25145e27f85168a2b13fc28a451989fe146255ac67b172919e633d8ab489f719e427d4de58cf6379a6e3c67b1bc936860208da09b3f00b46cf4d99808636626dcc5bb1b7136ee33e8dba826f19f409b4d538cfe354a6c7c2071b1d36261068d8883df01040f7435f80860d7a1b1c04306c50d76021835c86b7010c1ad436180860d82352c67b0d491a8e33d86a28d4f19ec35346a18cf61a82354c67b0d51354633d8d5083a700bc0e9446d8cfa11b2170c67f05c111c633e847088d319f4234446f8cfa11ba344c6790d1114f6283853c821300fc08440f5805a03d228fc5050a3d148628285208a77141c29d45398a0e14e229bc5070a6d14d6283853483a300bc0e841d9805e07620eac02f03a9075e01781d6868700c41a142d98cfe0b6216dc67f05b50b7633f82dc8a471414291468d8cf21a32345c6790d151a1e33c86868d0b19e43424be5805e2f9228ec5a30a39356e33e8dc697b300c46ad4229845a08a45ec458d817e0da42c64e1780aa03ac37786cc9c270d7c28483350c21384630880e71c0d383e2c58227044a1844705c3ef07e20082703c58b0b12020c6df4e058bee17fc33147998a0e07b43cc4e038c4615643314df78c7a170428385531bed35d6021842e987b18b43178a62945b12cc6ba42cb859630f2336c66d09361254514466d945a1284537466b8cd617cc3364def89fa35ce2298e02987f17041c483ce987b0b240394be580b6005c0ea4bc5987e2f941dc8c3c977f00fc02082bc8f8b37bc3e24baf8a0e1e625cac6391569214e4298b95175d2ee62a985e0975f0bc417387ee972b214c5ca82ef10a52e8e1c38d5c972b0bc43f38b07805a00bc3128d728f33154c31d87988ea71ecc3a948ff893e1a42438c625160d214e40d802f09f623fc5d7885305da20ec5ca8ba310e20bdc65d4baf90362ee45838bae977318945d7c2ed10752e565ca881a91ff00c428e88ff103613ec0e2883b172a2dec5d1c2211aa52e561828b7b85ca21c2599c25305820a7a583c02d005e0964163828a95df07cc5aa4a2b80aa28ac0464ab58b7e1a8a3ccc5bd0a6d1e5e2628de68ef71dec3e8878d09c11b8e31e844d0cc51b662e185e08a3b141431185590a3913ee70784fa8d9f1ecc3cc46bd806a1af204dc035013517f63dd86cf00a916361f085839c22015227dcbc50bea17f470f8e0b0ac2160c2f28e1909f6163470b85530ba22ccc36c86610dc51dd63cb87bd0f911b8e1908b7a8db32ebc2fa85fd1c2e2ccc05e866717720dcc08d84df07c21d6c3ab87590f761efc3e087750dc61b64224844708122c1c1af832f172a00a41ff83f915de2efc6c88165018a2ad4569807501112c1e5d1803b081a2c1c09180730192031455a8ad300ea02625e2c5f50bfa387c70585610b06179470c84fb0b1a385c2a985d1076a2ebc59980bd178a199c5dc83730236137c70983611c0a2e8c062803b00e636440918aef1c0e2c1a709cbaf17720dcc2048e13088d2f165d78e2908a201cc0628ad31c0a0eec20e8bc49c532ebc1da867d0cf60d847028ba3018a0edc0398bc508aa13222c7c58f088d385e71586070ccd381e067840d088e03ec3b8c7710def1efc37b4e0388aa01ca5accdf90f01181e0958e288b1b160c2ce85530a7e13fc2c6803d00860f345ac86611c06381430347b58f8e1ed42f84e05975e2e8c1dc8ad28c0f181c01f80430bfa10cc43e8bb9081a2e8a701c03f160d2d662c6803d0b06010c1e68041007e19f433d86090bfa17d433382b91c062c1c5ac829916f52d660208b589c0710e442b8849109a21142db84a11c06113442383eb068e36a2701c8571096361e23b8dcc94bf0ee452cc40d10f91b46368805494ab06ac295c52b0df528be3b986ef8f821bba515ca470d99288e06780fa943b28742488493092a288a50eca1d145e127452f4a1d893e128450e4a25944a128c52a4a1b94b2125c51549db8932)) (q (ReplayFast.packedGroup 6 0xe45fc8d891836037c092810901aa18945ec86590c462f9c6018bfd1b2e04865fa82730a1e20ca06fc03917f200ec6038ad315a2037c092841f06f60484084801d1dde14cc1af4121807e0ac415582a90cca14bc70940df88562fcc01c8bf90076301c11a8f2b00722fe401d8c0715a62b44090801d0036037c0f7842500e20d7a090c12100722fe401d8c0715a62b44084842502fa070460081ef0412082c5fd831917f908d62158bf300722fe401d8c0715a62b4415682b105560aa46008d9b0c2210945fe833507ee0c640bf8bfb1e5e0d8c1c98235079d3cbe01c81ed17f110ae01d8c0715a62b4479a84251e5e00ec60380391e562fe2212c4250856184279ac03917f23cd401d8c070556070479581ee9e6b08241058bfb064a2ff2798c70d0dde03aa797c03917f200ec6038f311b123cbc799c1230cd53cc615882a90ccd3cbe0848d89003619ac796c20b03dd3cae29785330cc5367e08f8d9e9e5306f40e84f2783aa365c109853685b3099c11282d89e4b148c1098d6e9e4703241d642df828e121416f4f21807e00f40d1447f871a11fc2364f1f82623c761f584649e370c0c6a84e5387d212847294f198c6236ca78bc38d08d12ee62de8bb89e2b1ba438445e98c5e0fac2f44f1387d63c4a2f4c4771abd179e2f485770bcd1ec628087b09e2711dc788c6831b4a28aa787c77b14553c361258b6a9e1718843558da89e13320c64a831919193c1e1f6842c9e0b0d64323842c91ff18bc47f4f0388f23732746c67f1d1916c62a085b11b85355e2538d569e03130c083842e9dff098416c4dc38b36370a6e3c5bf1b8d17c62ba85f09dfb096430847af8f161eba77dc25f01e20a2277cc5410a213bde31f82c719453bd623d86170d0525c6187810892c325c477a896108ee25a277ac47508f625da429c56110a601ca4b8c96312e211e44be4ef384e6071a778c1091ddf038406f86108dd71cfc37547479dd21b021d9c5770b0a0eb21d5c3b30afa0eaa1cfc3a7073e164a19cc74706713bb629381de9dd702f438781aa9dd31bdc07c4ee7804602e43604ee584fe03d21e8c73f0e010f2e1e583d09a8f137c6a34ee380e201b422b4ee18db6022276fc5770b0a0eba3a3c7470de93b7667a816118653b6e2e98d4c8d7b01e435e4ed986da17f26aac2591aa936b632581071b5a374a76bc6490b9207b429b42bb8c521a32159c2bb0c060aca76ac117019e103407e4ed38b9e0f3a071c0e30c213b4606780ec9d9f188c28f471b8812115a36fc71b0dbd3b3628d83429d9703440764ec39d86021a764c6f91d8f1bbc0764ec580160222760c0751d813b0e52386e49d3f03ac74f80fa9d83026475f86e48e0f034c09a80fb0df61c1a75fca4701113af630685ff05713aee10781d49d730a241468eb78422074a6aac63f056929ae0188d549337266c172892894870bb41718952947729ac5218477147529ae23d847914d53ad617889468eeb1dd42884eb381a603e2758c07901313abe05e80b317dd30ae0128029004e30aa756c37317552d4e5cc8b530a4e2ed2755c3fd01d9153636687230a9928fe1f583e7147d3aa624484f69d4f382c21847bf86f21efa752c1b9038d248e17882e705de248a751c34508293a860758e9f8dde1be26a9c2211aa53a760ff8dea935b098418182da92f726b453d81c512f53a0e31f8e829d3718bc34a4e9983da0af22f7c5ef0ada117274bc2c104a60a82743c2c71d0d3a563ec87cd1d271a5c34a85651d2317ac3414e8f8b0e0b82746c2610c213a0e3128e829d17171c32383590a693a260e2861d0a2515ce2b982d69d0f09646c64e858c46148a3d2c6450b9a1e92741c2c70ccd3a0612c82c7050d39fe05a808c88bf0fa422f4e7d84b6397a73dc6831b461a5273cc5ab1cef18ac6b745718ae2117273ac07b004139ce2d086829ce318ec29e4e6f84b63752736c5010c6a1eda735c25b05b5089e11382dc9cd3031c1d64e6784b60a226bdc62f1af5159e2b386829ccb051c16f4e638b9e164a730c38d090a11ba72fc2211ba9160e2c183de9cbb1f4c36186829cb7167430a86829caf0fa47294d57871a355a271c6170c5e10ec72b84e29abf357c22e85670ada1a0c6d186909cb3187c3db4e538c2e11e43d98d5f08ba1f4c7294e578f1e1e343618d591cab1a0c2b286909ca715b43484e518b9214d20dfc1bf03a1393e3b387cc9c9b0cbc1ad4e4b8b8a19041bd83830a69392624586849c8f329c65083b917e539166e4845c9c870ce43a380549c8316a431386849c7f0dec1be86629c7b32a4650840d18990d062d583411add38ee3da87d29c7308841234e378432158a6fac47708761ecc6fa4e359a9e38ce10a82d09c631b3438e81dc9c5f090c122821f03dd38b620887550efd38a624484fc9c3f12141d447b39b921b0c3d94e198d7e1b926ffc48b0d1137ce1c483c88d43173431c86a09bcf17346e34dcf8ece1e6a6d4c5ad09061a126b5c48d1ad316b43454d6388f635aa25ac5cb096a1a826abc48108d12e5610b8562945b0fa4515c38708b9288e20187630efd1f461f684688f8f18e42e586a08ea31d443e0c75508210f2e2c283ca8f7f0cbc1af47bd8d8a11722c6c03b0b191eee0118a2a8f7314046d447b38ce237fa3d8c6331aad1eae2508d6885fb0bf46b147a78c9628b23d2c67b1b9d) (q (ReplayFast.packedGroup 6 0xf2a6f3c4b11bcd144e2ce86150a253f36078816a9ccb11341f687a686b70df41ad4481890239926abc3ed1aad214e2af88529cbb166472e4445822e1112721c3671c85022e0f9808a83c307e40f04283824e0a0a6cac1131b29383e33f8e0e9c27010c7094fad86ee3eb27bdc0d31ef5037e08681aa808f037c0234df5892237d278cc5b31e313eee0928fba9ed700bc7b546cd822a1b327b4c0b31ed13db60598f6c9e9f07cc7a74ef3815a3b02776c1f91dd91ece0fe8ef28a0711e43d9432d8a060cb27e0c0c91f813ef60928fbc83ab084c0ea4ea583e63a92772c1271dc935561638d548f6316e43d84eaf841e074a3cec0bf1d5d1e5e085879c88cf190c3cb43318662119a7e5c2150f2137fe35b8dfe801300d400442ab86f20aaa077c30f01dd39361bf8ad28af70de472644fb8af613ea6ccc3791b31363e0178d8e9f4b173c05482469cbb397478c425f84be3e920a1cdc51bfa050c6ea40ed822e03b27d0c6391f413f260d781ad00e53f1e078828c9f8b0e34242846c9f87192429e4e01842a38027e0c20f049d3efe10781d09f7b1084084472b8f6a1cac14f4fbb8552106c0844f999f320d0a7dcc6470a753ede01b81110bf939de0e88e7703a53ed631d85349f670d24007c00f01313ec6226842e9f5f173c1e641d58a360752755c0d1022e3aaa7d6c205023a17f27b5cd8f1ed618ac1a04fab948e3e127d4c01906853e9e31e84369f4b09740104fa38b820e242d385928cf3190c33c4fa18d5e37927cfc5cd06221a8a15dc48d057505160a28f9d828636fa6ffc6211bfd091633786f70132002c07c423d848a161c11e4ef98b2e3be269bc3ed097611a2697c5fb056d303e6078d37077234ba7cdc46f02f211a23e8c4bd0fa13d4e0678f529ee30dbc19583b71ee13b460858ed081cb291c7bf40e381ca038a7c2c0751f093e662d5851e9efb0cac7be44a5899e116c2524f97837207727cac02906de37aa7c9c37b00e53e4626f81aa9ed301e47b44ebf9d7e1b2a7c7c64f0cb203627c6c13901113e2e6f58777088d3bbe03a80889dc337ac38881aa9d8f19443268eee8ee70a0477040c7825a031a222c4451d8e1dca798cf3103553e261c083429f0f01d404b4f85815a02227c1c37f08ad3e0638181349eff01dc0444f7382263dca7bec36906913dee0868a5501f53d4e0858ec91ea53de6154820b05a13dde05683bb1d813dd603a80ad01312ad63578ab49ee7033c6ca4f71881e0d2276cc6450d491a9e2e586a6850300ec76c4279850209e43084f6f86d20edc1ee4e4380760cac721428381ea09ec14186109d97044c7654f6d87760262766c3811d993dae1038f289ed30ee404c46d1804a1b42517c075010d031e01580c700e51b7e2e586a88793173c1e4408b81161b7c75246cd81a209cc07541e180720db429386cd0e3a0782221c10d01a6295407c40ed81da28bc221406780d6019a6cac1ab1b2a03b27b3c079012d2f7e190831717bd3d962068b049ec70c841918b5a96e30c8418b8b709ec301fc6df4f5f962a137c5894427858e109a7a0c03f00823af2787c3e91e1d2ce609e8dbe95b73d0459c827515b53d760578ac69eb7174c5944f59817202327abc271022a03aa7aac10b1ea7033c07c41a78db6069c2fe4f51846e2b0a79fc7790f013cee79d8b9106de2eaa577cf3f15de2d127a7c2751d493d3608d811315c93d2e15481ee9e9302d47a3c077010d3aee282850b1d753d1605f80b1158d3d0e0c182469e8309c41378ad89e7f07fc0fc8b349e7b00a40138b3a9e770dd41b88b889e7302d405e8aac9e6f09fc2134f359756137c5da4a2586f628925d9cbb3174a13545d44bb389be135c5d94f338dfa03ea797c5d316c92b7656e83ff16f93cae07d8771088504e609c81aa884f141428584269e4f143c5924e3f821a03ea6cdc03b006e2bf21e7c0a1079d36266c484df09ba2ec26c4cba709b62e925eccb9307fe2eda569c5050a120d0a11ac5050a0e38dc5ca82348e471c8c3664a258a0e142420e835e93e32edc5d684df166127be2a08bc6914317fc306830b056d20ce5a28aeb04e62dda415c5050a0e017402d85628caf05ec15b453396ee0c945b345319672143c5b9452f8bfe17dc71f44278422075219cc68f143a289211acb3116f20c945b541218a0a141c037806d0ac503be2e584c71aa1037e24f849513e1011e4f7849913f1002601b800917d501162bb857f0485006e092841f0211002606f862500722fe400482a917fa037c01d8c071b3e2f9c00d8c1117b2188c32a8c031b2e048460d401b9b3e2f9c01c8bf900120aa45fe80df008a0ffc00d8c02808b00e45fc882b04e62fd43118d968037037c01d8bd9180d002606f803b180e00245ec8c02801314bc5f3803b180e006c20f8c11084e306420480df00722fe41ff80091056011411a850d1b2e2fd428782731836195c5fe404589a63032004c3ff00120014022804704da0ce4077452f81be10ae3128d9e85570cbc1a14235801201140238443067a1d0c3bb401b81be00e45fc803b180e362460d8235182210ac03780710212006c06a82ab03dd10ae11a8c110076301c01c8bf91b12306c2158f33021110ae06f803b180e007400d80d506be0aae5f3803b180e00e45fc85310be618945ec86231e4e300c5fa83ff0a1e228211ac03b180e) (ReplayFast.packedGroup 6 0x1b143a987d90d2218c44e0810708660d141df83d52139429e82e90671411427e82e848d1411427650385a50d6a1a1282ecf01205e282c84e905d0f8637746ac87ab13f6159e1f684bd0acd417682e89eaa13b427c23b909ca0bb11ec30b8e73129d416624a8e569ff3094c30f87b49e03278c753c4c31ff1397624a86970a061f4a1a9ca071cba2822040c1070c96130c2e780a9061635dc0d0905906a607a40f28dad1d4e3c04218808106a2183c1218607056d36b6096807306f60f2a1a9c30b098636b46e98fa506a6088c80150598152173c065905c9cbb166472e44f59cba12cc24586b7089a13d272eca091cba428c4f54e5d889a397430b89ea9cbb40bc5058a0720b2270461f8e5ca14b0d441e54e5d85f6397282cd05913f6373481589e2a14711e4850cd5713f5427e2398477026e27ea61fcc3f140e16cc8178a0aa13b05044fd4c3fa05e282c2dd89e30152130c61f452b835614ac7aa509b86fe00c401e80c51c01426632c841b0c2126ae05780df13563d9a84bc31d1a01004e009870902654076110813f203937f62d38e5f0c1a37f46f14e638442398a84ac3eb093a28aa849c181048142462d385e4a0db033c3684de38cfe378a811c37120453c962d58f248bd312542f4500d8c5e41b2296c62d0a591a9632186a484c3162c1304fbb897e4032070c0e11f751d1e01c87469dbf0ebc1d58edf07163e246f4508f8b8637a2846cdc90f29422e2d48522a1131de42eac5b507aa1752843c0790e0d12c635984b0a10b12bc27b4e9f82163a7a6e3c141033912c62588dc69d3f033c74f508389721a82839c64720e51cce542849514ed15ce3998dc90ae53d0e0c28f42a10317041e64f2b87aa1762344c1111e550f661ec83be8ae715cc23246298c521a222bac677043a166c2ba456b84ae19dc23a849507d215aa83fc49b0d9141f625b84f8a0f706440b5504ba0de128482550778b9e41da39bc3770bf91cd639b87db0e6a1b141f5849f0d3215b423250798b22090283bc0a9048141d609d8020a0e70d6421b507189360f54270506f8b76128434c506d8b76128c34c506b891213e27eac091027a05b26ebc091071e0eba6e2c5ab1b8a375c010411f823e04226ebc33f0751153e2de86470a9e14d22c3c0151fa90b7616e85871bad41a62cc86829fab016407a4d718b5a35c23b6c03f007a066a3b5cfd50ed915c609181088ad71dac2b887d50ad61eda833c38d09061f42832cd7911fd418e2d988fe8ae319d434887d50ae21f4a830c2ab0751417e05485cf20bb378482dc591048540f62e1867d0b4e40f26d2c0a903411f063e087d48acf121478b452d8b6e14b2231cdc90d86159c231445f9b4a117a82cc64b07da041c25e8430a0af02c47b3500384c6400a82ac141026d414e05781aa88db0e4c23646ad8b4a1ab4342446d897e11b209bc4bd026d4146017802d051935de1858d76a09f054472f45718f6e37242b84db18b3636c2826c49f1cad328e1858ca2a09735e451545f18b3e17c26f1c5c31bc5277e25089dea0930e04569504786fa10ba822c5f9086d410e218842f07de0d72820c2e512f9051e0a38e6a9a6f0e342428d368d4b13143524e419c820d0a6ebc643098a375a81fc4c11f8b05047e2503d871a1214807ce611ab60fcc1fa900f0b2540ee0cd869f03393c6e067810b1e3540e68178932a06f0c4481ac4c70dbd104e07b8412945b11d4516503387aa3bca291c031005e148a818c3091aa528b62498a2ca05f190c2628fd38b9a3e7618886a8977f015c01042618bfe09841808fd3029a2efc7ce502d8de21d6a80bc5890c21383e31e862504b6383c737462b8c560b9c80b502b896e3fe2814c25f0c21409e30b867107ce3fb25d1c49d1745409631f8625058e19a2811c50f0675117e23c845e88c711e4231502185de407e178892aa03b0c1416e50178c561ac480b901b85e2255280bc62b0d620bbc1789016a033261c2a0898ca02f04fc72f825b125540561828fd68d7b1af43ab50138bf6180c3345011893a28b2255c041008614f2235c4ab060e11aa805c5cd0d51026604c8f8d935606aa798c077016a3e3278dcea101f13a3e06880ea944303440898f30880f00940148406860709841818e8f1e3518ae35886b70c5628848054fed8a023fb2807c223043e0082806c3931bc13a063128e80a0171adc508500986163a62803c5010b7215d2802c3ed0c213c1e2538f069e4b007c19f8f24a007099401050018c9214ea7ffc34307550aee2d682ba9ffb02f47bd447f895a050423f4ffb841608f27f6c6330f6d35962e286410a6d354606b80f4861b17341868d5099b30b944bb462b8d623fb21d2c62b1ac90e761ce83a50b25322e66c832319153fe61c48de09fdb1adc7f64ff78c763fd62e4853c9fe715dc2c283a89fe315447f7c63b0a6d35962d58d6f1aca147a7f6c99305da26f47f5c3051aa53fa602a874107b93f9e09480f49fcb010c1ab8020841f363c11f8247041e3f627f1c54115313a262cb85410b621ebc7444fe1842e093a74cc6491d31118e1f484629fbf01047044fdd827e0b727edc67507d21ed27ecc0c5049d3f5e25b80a9033d35960e68d649e4b148c79281d09fab37e42964fd384c20c041704de18b9e37827e8c2fb1e31391647f83eb093e39143e94fcf997608bc5f040a18142)))) (q (q (ReplayFast.packedGroup 6 0x32ae2ff85f70cc931a6282850b04cd304e16389ba94a316242bc83ae949b0b944c8494f8cce0e0c5ca486d81ba3d82435c5ff0a0a141c2fb820d10cf199c1c18562908718ac35d47ab8b323732296cded1b8214b23c7ccab1a7a135c6a4478d9956351426f8d3c8d5b11d46584641934e29344b58a511d1229222e5c4dd09b634e2272c55f0ac201ca1c9c4e5072637fc43144e58726218c226803d008613941e5885910e6217c2e58861093a190427046439a76304c1dc8d308c830e4c43186b110ba358c43b45cb872611fc431454f981a0ef469644e19a8234d41dc8c1887271394021803d09c221cc2e588771f420e4c43688610a9e21641ea84930d5635022e5c4cb00b2017422b84e110e6139432088610906172a320c4e509c221cc32084950c7a2d64307848d09ca010401f8d4919aa31a432f8d0905720a64421464188e6172c430847510b9172e1f68f168b7f010c01f85ca89c31394021803f09c221842df85cb87da3e9a2dfc4cb0b510e4e2728043007a17147d0835310da0e4c42c83d50ade217c24b83471a5515be32183ed16b10e4e1c9856e89c31394021803d09c21254249887710b2153e2e5838907a513862728043007a13841e5885889c311dc272804308720e1c32084e107aa21b47d088770b7639146e6885f0b3a219c2a785be8c830e1c021803f0f1e1e346e48d5914561e543d583e510be21dc32184368bab37b41a945bf86a618b482c885c8b53017402c84568a771704021803d0a230e241e644e58a222164272805900ba130c22b45118a22388c43945118a221394431848f00b2017421c845710ba14ec2d484e10f1e372451684bd10c116a62d4862308e61a3229dc3d510da1ad46be451190ce14ec43985d500822ebc1a986410d5e18542728863091e16fc2d3853f0a221e7c3d8885f09762184805885c8a23167430a878b0d86144472d833708e611dc1d4838d10c119062ce84e510c6123c43b8ded0fa61b0c77a885c8bab219c29d887309ca218c2478043008221b42ea88770c823fdc1a946418b3a37b42a090890fad1756272886310da0f54433805b00ba17141a985630a82350c34f865f1a2a0c4c683453b90ce1394431805b00ba14ec43b85c506a61aac2ea886d0ac60f542a08d428bab188424686ac8a77219c6b584e50a76218c0218041097a218442e865b1af23ee4316886a8a77218c021804110be36e432d86b50c9a1f5c29d886d0ef20d4c2cb85d489cb1394256886089cb253c27484e51ad117162e28641095535a642e84791ad221ca4a7c94f096e21624a7c4b9096612b443b885f129e218282ec5531f693e4e31882fb16652d6601f8043086d026603a80988e6b010c7c9472b870e1e541a5cb592051003e02a85fd0e7e1b9c007834a8ae7094c30f82c10e5515be2e583d285af127c1f587350ae60b5c3e9856f0d313b4e1c48ed2a05318cc6d550178c4a19f42c48399205111c633e901708e139663168698872b0fa472c40a7872a029c1e9504d820e4022808c0910761099e10981d2844b099c11282e09b5716e46d5500580fa0082737c67d200937a609f8e6e9437287450d4de58d6637922dfc5bf1bd13c2e1be835c8eeb16743ba8f0aa01716745054fd78b220ea2788cced0a1e32d2199c06b06663c8a785c4791cb53c0624d89dc9db3169c1c480a920c23eba750c2e713b935e65168d7913c5274676b89d09d2b0bec2f64d5d88f235743628e949cc306c47eb43c58b220f141234e4989823f4a201c3e7080538960a08e609b53033c0858ea0880710ec201476b8ed610522b5c6310ad5358e317904c987f16cc34b4a0b87d211e478847c587aa3bd43e28d6288bf117c77a4a09887633ca503c3e908ea124c78845d58a821752501c5991de9118e23c846293ff00ec01c852c93f7169c6f149e38b761284348494f870e253a27ac4b909e91c8e2df89e28a971c8c2a549f386f60d7a4f5c63d0cd1278e2d18e249333032c127435394060d4c6ff89fe929f16ec72247c789823e82236c4c70f8d0d4e2368ddd1332281c1a989f31ab21ea45058a030b5a0d4c4f986210d563c2c34286a113f611cc4f584c7129d1ea624c862f0f5126662368d591bba280c2d6835313e627ac31086b50d0a36a423989fb20221e544f1856d11fe282c2638fa0929f40444f1446d8f5a280c2d689eb133211cc23a89fb028240fc730846d141617e44f1894f0d0a16ec35a8a0707aa36c24ccc35313e627ac21d83e70f1a1d8450185ad1332100c19b848d141227ec24884e107520e141c4879513c61b141ea87d9140e36e450586210d592826501848d0b5a0e341d449999406187c15d899894072824178894e93830f542cc84e10f8a1a0a434c3110c72402a27ac30f1db10d4e4358a0310d227fc31e844d09ea0d4c35c8e0290d727ac27a886913fe2824851859d205e282c7808dcd214113d6310886b10d227fc72485950b4a13d2435c8690d6e27fa434d05d141221a483389fa90d321a421c89eb1e024174504902f1416188451684751bba1e342d69071140e1ad4343486993d63c0482e8a090c7a40bc505849b187e21a4435909d0c1e0fbc1f683f113f628b436287d90d921a4417a86311382041c15e81e9004216b42468dd6a13b27ac780905d141218f48178a0b0936188461f90a713f60e1c516909f0f02) (q (ReplayFast.packedGroup 6 0x14be315826088e32f1c5c9850f168d098613085070146142c10a81ef024216242828509178e2e4c5a38b570a1e38145478527174214bc1ae8a251bc109860908505178e2e4c5a38b6b0a1e2a4c125898683c30bc44c6858b0c1a09846ea412181460864330865d03c211c441581211a0e29ac16885e504fe228430685f702ca360427e45e58432028c23881210a0a142c30681d31b0917862c5860d0bc111c632e866108e217fc2c085890c16141c01f803d0086243c1e68433112a37c4464447188e2141432e85e50cc214247c4872f116625ac27282ed059e269a238c4710abe08641268d9088e319742c0909083c319740f088ef11e211c42f284e5059e26bc176897e8bcb16042bc824d0bc911c60f08d0704322a1c32e897f049e3c320f0c65d0cc2141c051850b043207bc0f085810b16091c2ff860b0c1a17dc7d28a4d13e23d0c0ba8471085a28ca0f0c65d0cc2141c051850b043207bc2ff85810b12182c2c5860d0bee27c47a18de103c205dc2388a3394362f0a0f0c65d0cc227c42ff860b030a05f421840a383c2028c2fb86b50af21a1a4f7c5890af2376a4d9ca471cfd26462c085790bc619742f2498d85ce406a4b7cab1168a08bc4c982e712a922862c485790759219e11b82bc8e5f2f6457641e18e5e0782419caa1163e08ac58d42b78a16142402f8bbe84c3208c410814483c30984507826103c2028c15b8b2f0bbe2cc215bc32116ee177c5bc426193220adc11882610b1618342fb82871dfe20ca15bc60d132217fc15a817d056d20ce4918a5c8c83039c70880911b7d098605185810af231a44dd85e283c320cc05185ff0bee14fc39786690b0215e42f182b7024a09842a589bb1c9a16042bc853f0146178c7a085d10b120784104824d1c1a01ca0f0c5310a7e3cec15b82910bfe183415a817d03c1152e2838509083e0d7a130c5ff0a7e1cbc2fb86690b0215e405185e3056e20cc13085d105220d94227837f06f6219c450823102fa26ec29881e1840a3cf4320811912be00e40f08b3f167a02f4293854a83c3143c0dc8b89170e02f40f0495f966a143c5a648a19cb61f2c6fc85810af214fc05185e30bfe16243068507056a076c6098faf05e226344af902912dd219e2c4857908e60ea2419c2610a0a0bc44c3472f858e4084130465785de26ca2f0c1451ba90a262c085790bc1098648e892104c20a244de42b78bfe183415b82311d7919067938b1a85130b1c2fb860d0a0a142c1438eaf0c1a17dc1448a0f0cae3bec0af81531c0d098648e826105c628421fcc5810af2178a164cfe3152909be2c485792021079628585091065028e282850703ca1cbc0518e370cc219741638381176e2e4c28285070c820fe42448bbc8147079439785ff0bee028c137862b0cc509be32f826f178d028e16485ff0b02162430686050a0a141c2fb8905120e2a3c3158e0508a611346b98e1314c22e841a38a3301460f32397c1e5058e219c282850713de0794450865d0cbe1aec43385810b16142c2848b5b00be015c568872f018a0c2c12382a9033604f483a4ad180ae017c035860715a22b72397c8670e5e2b725adc1e50592093c5ad472f99aa1cbc1258b1f09be2d8266acb67165e0c741858b8296b7219c45081e50cbe19745ad8add976a2b745b14bbb8af217dc0b1868c96b70794450865d0d76219c568cad117562d8456ec24b0e5d2b4626c848d15073cbc5dd4a7f80ca01742ff860b0c1a18142fb816102ae3842450c1e50bfe182c30686050a0a141c2fb88a1105638dc330806514fe27c45db8bad09a613645e18bbd02ae05fc0c1816302c2384253fc1e50a0e1414163886713df29fc54189af1d1225fa450c8670a0a141c4508a7f13de2a0a450c1e510ce2f1c164872f04962dac7e5824f018a2acc5689033175909be2138b470a1e39345c9423582c60ea20f2c5ff0c1a17dc0f282350bee0794282850b04ce183466a82870a0e196c4508f4110ce14247b18d0916c62d6c59b8b1f04de195c41f816102c634b41898f8915ba1902696c5ff0c16183430285f702fa05dc7084d098496377c4aa82e31255335666a81e49a0f1414283806b00d2158a66ac5050a123e24658c589172b15e41d44a4d8a0e142478548a18a0e14140f28217172a14ce035824e83cb17fc2fb8665196217fc2fb86690d6e07942998f629067052c6ad45338bfe18341858daf056a019c104824e83cb17fc2fb86691c9a1624306857903ca0c2c15a82091e46093a0f2c86703ca1cbc12585328e5f141428390188a6716042c588a1163d079666a8533165e07942c0858b0616090a0f2c5ff0c1a032c127830b03ca0ad2299cb77149a2d140fe82910bfe183408c853306362e0c11882b916aa06e40ee86d30e5e0b0c1368d9f106533566098cd50caf17fc30681810cad33562998b2e996317fc2fb88430cc932ae3328669089a1aea526c5050a163abc5264c138bfe183411b823305692936282850b03a618342ff8207056a0ae40be8a0f9ec62c8418f8b1e937714142858eae932316042c588a1861622840bd824290d72cbc7ad8b1e90cf2934507886b1376264460988670b1618342bc85f710863754733815b0d19219e2ff85050a0e17dc655821310cd304e4c8886b137618342fb82869323304c435c2ed132108d64358667056a0ae41c1817d0469) (ReplayFast.packedGroup 6 0x1bdc6f583651e760da45c3835f081203f4148829910562d32001cb8901922dcc08a8025007e28cc00186f3000e001456180350d96291c03e8b3b04e61b340758b0f019a0044043c50b0a1200ac802407d9712001c0128a3301922dcc08a8005158600d43658a4700061bcc01f850b0a1200bc2ef826d01d603340688021161e01f4008cf851551001600186f3007e03245b981150a0a142c0028b3b005e21b458780d101d609b40eb400580061bcc0438b5d1712001c519803f01922dcc08a802504e61b340758b0f000a004443686cb00561c54554822b038d021e0648b7313762cec3668187161d001e0648b73017e02cc5ae89f11585000e1528b89146603245b98115004a17fc2fb8deb00762e1c001837b06fa19a2001c025171228cc0648b73022a37ac01a8ac300762e1c003800500061c6436e875d0a0e14241ae835f0a960ed41e3840917162e3c26980ed07c20ff45c68a4d0f66021c59d8aa91376058c5074a4d806a2b0c01c8b4d049608cc5ae4a3386ca0dcc1b48a331715292611b8b7c937b02bc7b3471f845608d22efc5050a16075a11ac077016e021a074c27303ae2cea064c0e916ba03241918b24819303a45ae80c9054a291c2c485790bbe08d455445df811a1414285822b1d6e2cea074c0e91586177c5548fab0191177e28585051d5e2cec06486ef04ea16242bc83a902ba058c5878b2501a226f2126c27501d503a60748b4d054a1c7c12685df164a044c59d81f3018a085411b824f16fa292455a82fb011d1c7e10a852e8bbf032438a80e9169a2cec2ef8aa9045e3d3a152cb89017202f455485df164903a61268b8901d202fc0598b5d04662b0a074c0e904c20aa457d810b14c20a440128deb0dfa3d52074c5050a1603a437e86e9054a2d741198ac301360ed41dc8eaf170e2cec52681ff17210a9613082a5062a2df2064c6f9019203a65338260819303a40128b4d007229ac0648afb0216294c12686cb17121834282850b017e02f45ae8b25042a3abc0958d84851310243cb424d951e2e22064c28916fa2a4c5ae80c915522a547a840c98dca0a245be8a9316ba09341b28065019208540918a6b05a200fc5a680390e3e0094282850b1d5e2cec0dc81f31f96077c2728b910a4e2e1c1bd8a88952b1b942b1c0ad1f0d09360648215024600fc039817d032600ac5928ac31552158c7c340c98a0e142403580c501922b0c5c48aa91eea0ed41dc824c95270a245be85810b1609240c98240951f0dcc79d866117150a2617a85810b1608fc5c98215024629ac5a68039004a19741448b9105a2197c0fc8a899716045c3658b890c1a141428585f7017a02e45928aa91d5e3602535ca6b16992a1e05e81aa94d729ac529c1f914a62e42535c2910e3e109c7cb8b3a93e7102428385090816103c5c589f3170d299e15482911eaa2bea530c039006e2d341548afa94a719745c9400d801a021a524c03916763cf40dc8e308ac702bc7a842898a0a141c1b282890ac62e42144c36505120db4519c54b170d28960678e1693e308dc1898b7c8bbf16242bc82348ac7085c2ef8562937b044c07549af84c225ac5b9832516b9269e1178ea4933b07dc14c81dc931b16042c58fde92ff17fc2fb86650cce04a427248418bbe21024a7c5ff0a0a141c2fb894f0cc925ae283850b041207ba495c5e1008216042c583051c12178248fc02d0a16142403f80d7004121066838fe09057141c285820d03dd03d60b28e068147141428585f71d5e0a1a047c08f0a0a028c415801500b22f9442080f515b520ae051882b107e24ac17285e1133920ae17682e3104217844aa442d89121aea0f0caf5160a149c57e412180b6074a051c60d0b16028c28385f7011e0a1c6bf85811376283c1208181047d023e090808f03c217fc2fb8e4d0cc5078631581e0859301bc03882d083c30784051896b00de01c415d82d083c3048405182610a0e078454c808f12d60de44b782c91c9a2d4c1b285d11512247c1378aef0bfe182c529843b14ce10cc216882b02fe195a4b7c72f172d195e32b8b2692d72b4c04742c995361aec1648bc691db23b41bb8375174923b67568bb49057046c26f80bd11da3852397cbab0a4e2d4232bcb1d0a4e2cba2f2c05d15a514be285850503a50a261b8837717150986283850b1e5909361ae8b86811f04842ff85f7049a198c1448f37011d078617881e0811f14bc14482610d6a023c2c485790bca0adc2828aa303c2143c1788a948bcb16242bc8085075914be14482610d6a2cec1fc8aa9045e07821fcc5890af20ade0b283a88513098435a824d011e183428285f704de0a3414483f9056e2cec56f8275203e26f215bc50f056d0fe632b8a94856f2d041ff8ad88513294c17789a684df14142858eb6849b197c13081210511023e0908bc70cbe0484051824d011e01bc168806500ba14bc30685050a16074c5a28d8503c208bc55880f102ca09bc6df41e183c2264a126c1210b02162c10a820b16ce0c8c18a8b2f21262e0a047c52f0242028c126812705a200b4285850503a6023c03981e11241023e01680570bc203c415b808f12dd0936090850b0a0a074c5a28bb51722098457583ff149222d4459896b038a269c1678073049a0fe2297c121178e1ad4130c50b0a0a3adc13042c98a0a141c164426184c214bc35d85f71ae1))) (q (ReplayFast.packedGroup 6 0x8406a8af11c9a2cac1d18b2d09b208cc06280110bfe182c2c5860d0a0e08546c88379164e195c219840d14b613dc25c8199011e2c8c17082f906a503361378b1b04662c7403f8e4d165600445978b2906ea07fc013803d0062142c2848381154201ec01080cd01aa2bc408885e287032c7401c8b09165e2ca41ba8b1b03fe009c03b8ebf161201dc58e8e4d165604445788d9f04da022e117808a80ff2cbc594837515ae0e0455080b90bbe01fc08a81171642426c595407f84de2c6c1198b1d00722cbc0ff802700621b2c523807f1efe2c2203fc233163a00f4285850900fe21b40108af1019a178e3a3829d046e2c8a2efcb2907022a8405c8ad7165e0dd41378b1b03fe009c01e80310b0215e443585e3106620542ef886d15e2042c3dd45df902a2a8456b8b091e8e1b6c2ef85fc87032b5c1c085df822e177a1c0c03d0a12142c018807b0042033456b8b29165e09bc58d85050c0a02fc58f8233163a06e430380eb0dda1b4c77683808c0f2b5c13a8b1a849b2c8c58d8233163a033456b8af1053a3ba4376824c8c0b2cbc1378b1b03fe009c59483750c0a37ac3bb83a31c9a2cb456b8375165613641fe84488c0b141401d83808bbf393459544698bfe17dc21c866884df09bc234454b8a16142401e807b0a9505160018e4d0289152e010860b0c1a05ec0ba80e6838f00f4305860d05d605ec07341458006412470240f5890a356a043c003010e05140018ad30a0e0ed46cc80f5038e017404a8003025600c42ff860b0c1a18142fb82eb02fe1902237cbab07722e7a0a2c507076a366459383b91651021e0018505010e05141c0c2ab164d0bae09d8b38828b000c28285091f1203a404a85810b12162c30685050a0e0a941e68b9f028a05545dd8b111baa11bc1c08a3506a60bac4ad446f9462256417589e087030dd405985410d7a0f7a0a2c2a50b12160404a83cd028903a628282ab172d021e0018087165203a4095c15f02c22942074d04917560db41a28581012a162c57180e9070204ac2a580cb048e00c46c5896b06fe0a441548ba515fe3b547a986f9148e11ba2a5c0950b02162c121438196fe16241a28581012a0f345ba838106322d821c0cb7515c600c42ff860d0a0e17dc4dd8b3f051609cc4d088270e5e0824334837f1c5503a657185890b0202541e6860d0a0e17dc1c0823112de03a45ba89bb167e0a2c13989a081d3141c4448ae30062181c1bf8ba5142a0ff40748d2c870300945d58035012a2d847a282031c9a2e9408b85fd0db611bc1c0817d15fd11be1fe8ba707463e1455644699c9a0f862ff85f70cd10e06085906c86bb116c207870682970aa413040878006021c0a58b2d01660e8c7608aa08297021c0a5800283af2ec42068b02829716241a28581012a0f34074814594a2055c0b089ef15a601c40a28ef3153d0516282850b03a617dc306828d0b16375409c82751de62a8a074c58b0c1a141428585f702aa058c5dd815f1baa2b9c75c85050a16075c0a28b42810f0d141b480b3006a000c2bc847306ba021c528815502be2b546eb80e915a5051613a8139932a2694175892481d300c4282850b0a120174038838106fe00840e98b17162a0334585811707fa07fc36840879612021c2398a50810f11cc2c48581012a0f3401885790bee1a3407488930276021a074c13915e2056456b85890b0202541e680b30a16142459880e90296051423c84771da240b41ee40e98b12160404a83cd0a0e010407488890cb6195a0a2c881028a3a821aec4730b120d142c08095079a182c098846f06ba0f8423b847b14250f861ae84d908e6182c2c4813108de0d142c08095079a141428583e1144e28a415d8957133e075c0e28e4d16810f861ae84730b120d142c08095079a11d450c85790bee1a321aec36901660f743ab866f1ed10a9628282aa8457276c19c41c797520ee45ce4139807e037404340e996522cac04a85810b1200fc02180e915e20f3452f8b2681eb0eec1de8b9681db0dec2a5400781f61c043a78446800b04e47c240039962001c0018adf02c22c94002811b171613bc5c9400580062b7c0b08b2502ca2aa40ad8b0f000a3d24523870d016a001c26581aa81d317fc305803f008610ca06bc0d301f5021651d8a81149611d453a4007800e02140bf8197164a0c5c5be408595f6035c0428b0e81af001c0018adf005a035c09e8191131a36fa042c00315be16242bc808502c2057c1d840858b1215e459280850751032601e8e74810b0434069800315be05945548077000a3d2436d86d70df61c5c38180f902660a441718321135e2dcc5a68f371d4a2cea003c5890af2001c1d88b8f000e2e340428b0f08b61624305846900062b7c2c5860d0af217dc0af8b251baa1a3426889f905ce29ba042c00315be02140ac8aa8810b16240038579010a0ec203ec4d101bd004601e891e800f2e3c5c4801100fa2c9405e8007161e032457d89f31ef5032603e8b2501920c8c18b8a4916b903260018adf01aa00b401f800701e901f6001816115bd00465c48b8f00062b7c26b816116490016117822d0009001e001815b15bd000e00180c916e608040fe800596ba26ec59d400381922dcc08a800315f6033c00380eb054a0012003c0c916e61414285826d01d100160678037171203245b98115004a141c28486ed0de6) (q (ReplayFast.packedGroup 6 0x3d52027c1f10a0a142c0e98aee8023021400081f107c20044282850b1e6a2bac0e9804f00960044577826105220aa42958b04810b00041f0800300f600442828f3705562bbc0ad8261055202240428f35010d021679b8aef04c20aa402581f103fe02140668af31616137c7bd4089976a07fc5a04001800601ec476801100022e945da80bd011e02241d18ad3155e056c0358071162a3dfc370874107c617442e9824f16c5022600081451732023c0088ba5017a2ed47a68ae5004a0a04044408f8006141415583e1057e071c04d8001155e00440018ba5017a23b40478ad301d22c540d38f7e81d301ec4768001038e2abc1f082bf0136023c0088ba5017a1414285807102b63d343658a47011a074c1178b408003004400081a9002200041f088ed028a023c0eb811b02ae00943658a47000601ec00884df1766046c1d18aad01d23e140c78ac682af004400084df07c2000c03d88ed028a023c08d82bf0746055c04d8aad01cb03943654001800601ec00881e500f6000c47683e103ae0514000808f0022046c15f828d054a026c13786cb00aa291c3a08f7f05922b840ad8b1085930b24569815702b601ac03883e30ba2174c1278b0c85932b8c56a83b9076e2adc0c78ae884df023c008811b057e026c02a874104dd0a961d18002851b23b41f08145011e004408d80250bfa0226387808884df2ab455583e3077217442e98a9d154a031410a824e811306ac0084001811e004408d82bf000600c4569805d07463ce404d86cb00aa291c3a083dd172e2ab47bf8b1301123e140008ac7081a21b457f409b804a009c011809b153d023e047814b1b3507961d18f3883af000c28282ab00222eac05e8f35023623b45cf803b038e2ac40118ee0838f000c1d1807a82af2b8c0ad8b12828b0a9400140e98022000c05a8f5f01d201dc0118772819b141c2858f3715de2cf40f7840d05522bca04dcaa31e6e2a9a042c20503fe2dd479b8b3e80f7000c28285091f1200440018d8911da09bc297807b01ea026c0668ac9157a071c08d802703fe01543a08ac704de2b4c035837907c60f742e8824f010903360088003006215e42858509019a046c7a6810d1602035401f8dd70041033604d8011000609bc297807b01ea23b46c48031028a033457781ff00820bac58540cd800609bc29780cd006a00446c48ee0819b009c066815702b22c2a04dc01100f603d40018d89159e2ed408d81ab0e1619bc569809b06f211ba042c5d3157e0ee45af407b800600c401e80851b7e01ec528408f807600e45a74085800600c4152803d03ca2b4c14680850276023c0088d8907c23814137852f0a0a075c4c8823315de0b2406a8f4d019a06540828ed906722ea45ce843317810b2611985ff0c16183407380f110ce0b220ebc5790bee1a3435d408580060a945288381091e00f4284850b006201ec01080111c0a362414686af0d562b4c03581e504de14bc305860d0a0a065417584c5010e039c078824f010a075c1708541148229a423c8a7c85c300446c48505148a29ec53682e11509075e2828ba716862a0c4bd40858a0e021452d81d717350e062ff85811f390a3600881a509ee0a3425c808e851b000c1378ad300220a9470286b71b12141c14683810d722a5c29985050a0e2a34485898b04962d9c5b18b6116be151c08d8433817a0a0477543818022000c702803d15a60a3435c806b00620794137852f11da36242828507049e0e0447988f514e62604545824b16ca2d9c5b18b3716c211e408d844903fe02f46ce4381800600f4569806b04de00441528e05034a13dc14686b9049e123c01881e50a5e141c1c082e105e225d21c0c50705e2259a170c6150022362480584790eea2e9c5d88b9b16862d94541811b004e07fc2c6428d85c2000c01e826f0a5e00c430685790bee1784491828d01e2375c6df42e18022069427b848f07c2000c7028ded0fae1de4367826f007a1adc018852f11da18342bc850b0a1217dc1708dd700423f1c35c8381137216c449443818c3a358477c898e85c300440d284f7091e37b43eb8df913fe1de42db800304de2b4c35b806b054a362435c8505152223f44c2824f1b86092c2a28b6316c22d7c08d80bd0a4e3e2c5a4840d04c20aa457b426f80e22b4a0e3c03b054a2b120abc02700462a8a0a2c01102573e347b340f5817a3d72066c025004e2b62043cb1717562c147fe8bb51eca2e7a008c0030022021c06680f502be294207ac0310a962942066c0110006021c0b0803d0062142c28481c7014a0082043c011028a021c00180310bfe16042c4858b0c1a03342788ac702ae058c07a8ad3054a2ae40418dd500ba29fc56283cd1b7e05f40bf810515822b3435482d5143a09ba066c12b019a141415585e500620bac55c8ac5159600c42c085890c16162c3068dd502de024456383cd1b7e039c0be817f15822b3416a845b04df0edc4ee40cd8b12182c7cd407f81a61a22008c087000614142848abb1f122cbc1378b1b03fe009c01e80310a0e142c594837500fe393459580cd163e21ac23480bf00221c5c7db8af101aa36fc03d883305c2082c7a542e1963a3a941368d9e802302fc0088b090db61d6c1c082e116590e061d1871f15410b867268b2b09b20f8a066ce4d0bfe17dc334807f007a142428580311652033405c8aa100f6) (ReplayFast.packedGroup 6 0x20623a6d0791f5d1d1e06c8fe68e831d541f390270536105239ac63d1e0d101601480250872113420283e711811cbe23c84068e3f009c01485410a291c6e38d873b1215101e1f484068e370bc44054715804e00a430a85188e1f034c09946d79e9e09d438c86f301d51b4631983470b7212741c383eb0ea20efa015c02b12fd0bae01582ea8d7b00ac49545e180561782272c02b09c91ace01590168d5b00ac7e446a980561cd2040c02b01011a460158dfc8d1b00ac6d6468b80563712344c02b2005195e015900e8c8300ac81e46278056383a303c02b1fc90e9601583a4890300ac24041438056050a12fc02b04bd18160158e0085bf00ac16f45f58056382a2f2c02b1c0d178e0158dee859700ac165439180560e422efc02b1b7d16b60158d8a804300ac0104073805601ca2d2c6b9211d0b7609f830905b9163e814858d9b8240322c2c10f01f116062488f128adf18f484c40118076004208bc373022d0e5633a839480fb02d403e42d78c5e0b5a2a5c6150ee9151e2658a1a8a67186c80545318c2e282a297c617140d0b2672682c8814f130c053452b8cfe398a027c035009d0f3e1c483ce878b173c1e244638c2e118a25ac499096903ae08580ea84c7173413142ff81a23d5a042c367010900761bd801c80bf0bfc02f45238c4a3bea143c625050d12ee25d856e8a1317d42fb85f90be60a0a271c5a71dbd0f662da83d8897300a472144b588f6138a245c6b32105121e7b684d71f1903ae06780ea802302f400843dd8216033c20783491e65045e269811684c7098c187821f03d20f741234483808600f4234446f88de11dc23a88ae88df226c23d88dc88d30e247d7445f8a3a2462224c24f13a510ce2068c0e884f31941dc8c6687df280c6d187a887c7169c1c483a9066e00046f1428b8c4a0a2a1eec30d0c8a065415e43b18b76126c1f583872096104426c83be8703169c5dc4235845a08d21afc40f1ef5039601180e4825702bc09543498dd21d347d9433d86560d9c19e43398416049c13d82d085e70dbc01480bd02321b2a170c023015a1b02164c12906fe115c32c864f0cc23e3c1418ee507de3e62082c0a90b9e0c1471c40a78056173c32383590a7a0f2405381eb0722382c0828436856f343c5ff83b91a250aae192831b19c90a9605a8f7e851b0dbc1ba8d2284df09bc64d8319192509be192909684c3009c74e4217822203ea0f2c02b00e6380410b866483af168c2ac8ece822f045c20584470ee21e5a00ec41f003600741af41c58b220eb20b4c27318f5051631c86b1096903a65ee822f1969018e2c781aa805b18bc01640318b7a4172016c4990d2100ae016802b00c6096c01882f116f5018e015862520a100b6015802d10360b9c58387ee805b00b401588710fd218c40b4868101d22c1c40487ef09fe186c12b814503ca204c7e887d31fb6018c400414580562c1c3f788710fd209bc0b480e91012186c016856b09162012015c169005a19cc0a284ff0c36075c01582610fce206c14687e90c620bec129848710020fa47ed85730fa6076c7e8869303890a360eb87e71bbe0b8c3f7426f890e2002130c1d705de1f9a126c5b30bad079640d81578b4a055a0ebc2ed05e220ec018c48d005700ac01883aa828b051441880e910760bc43f3414585da051440441c78b66370a0b4c7f905ca0bb40b441c590262ebc406416990522c1c42d40638b5a00ac018838d09060ec202fc22103da3e92016c05f0c7240bc1888f9f206e3f4c25c8e49156a1aac2478063005a232c44188e511d200be30b8599141500b6016802b005e21fc448887b111616646fa845f034a04c40b3402f805e00c40b488d51226185c8058a0711f21654742416987aa05a446d88c308ea28b421d877a82d3185c2cc8a0b038e22da031c8ad05ce407442d40618b32071a02fc1e501d224140eb883f1166018446f8821038a05a4410805f005e018c35b86b5049e23bc48b848d04961ab20b4c0e9120a20fc02f802f00c607140328917049e092c65a40658b4a12340ab406183ca075c41f802d0056121c030814102d101860748905090e20840e288b300c200b4017803100ca06c44779067118e115c21d8c2d197a100465f41e583ae20fc48e82f31041075e41082e5160e21d20e3c4970f8906a61a38da6834f01d40568ec31f0d055e35a868a828b16ac0a2414b849e08f20a2c6230a4503d6325862504b239ba074c62721150336020803f0c1e180415e40c9808200f42c88585048d015619580550e7e1c6c1a440b1829209a472f404f81663e52024c08f00020cdc2c48579056e023c0588049009e058c04ec58900020cdc5ca404f809e2aec0598b288093142c04785051d5e013c024860b0c1a02740738155046e0932058c04f01622c7c05f8b288163023c305860d02aa039c04e80c9016602c45b040c99e8a2afa04ec02b0a161424064409b80020cdc287895f0a620a64579408f80020cdc450408980f20272027c0bd009e03d411b831716fd01ee024804d00f5021e38e8eec80f701ec07d408586560d2203dc6fd0e9a0d22027c0bb017a2d82008c3691bd5000e1b68dea8003000c72680032092000c03d83a30002013c0428001002207fc1f081f104060224025814b010d0226282850b03a62cda043c261052208cc2138ad915462bcc55e8f871ada))))) (q (q (q (ReplayFast.packedGroup 6 0x36f44ac45298a521aac2a8894d130a40c42a9c2ef124d154629486ab0a970b9c4c2452d87d215ca295c2e7130a0aec28cc2e3124d09a61cb86b2835b0964163828a829309a40a482da8347067c0d181ad02110d560f683548a2f01dc0994515819e3d5a289c0ad1e8d12c601180b71bd5001e08880068903034c09a446b8a0a188c308445d892a017c34a86970d8a17ba203c6051ff50f8e0948f82800b02b400243558b8e3f0c1aa80a90616091c111821f0d12008408190088763017c3b7873d068e0ec202fc4950fb21a5424a87d900be1a5a0abc63b0aa2188c332405f8c5e18c424a87d9187e11740ab83e3131218ec2d785bb0956017c23a8a17080e1f3c202c73b14c9017e2dd862f0c6212543ec8c3f08ba055c1f18989080a017c4e38a1f1dae07b4083830b0566197468f405f892a1f641f18c3f08ba055c4c4863b0b5e12ac3178631080e12543ec83e3187e11740ab89890b7618bc318805f0a2611aa22ec7d90f9a125423b8e9282af1f6424a869708ba055c3ec84950b761a542f6862f0901117622e8157092a1f641f185ed13a9117624a87d90d9211740ab84950fb20f8c3cc8a3488bb117414881570fb2125425885531d362742258c45d02ae12543ec8c3d0d2911760ab84950fb20f8c6fb890d0101055e0ab840588ba101424a87d900ca12c2289c2e30a2d12c61f18c3f13121b2434a85ed142e18bc4e687cf1471117623984950fb230fc3e6845d0962145436486950d2e17ac2b286830902144c51b4515892a1f6474d44b1892a1f642f6445d892a1f642f684950fb23a6c24a87d90d2e11cc3ec87cd092a159422e8e910d29117624a87d907c6298c24a87d907c6275448685bb0a29101624a87d907c61f3425884050d921a542f6862f08ba12044868c3d13aa14560408a348903154c4e88df70f32272222ec065080b1f643e684b10a2a125461f83e3131218ec36486950d2e17b431785af0956101424082e308ba145e0f685190f9e145c4d145199352145e1858d548a2b12541f18c3f13121b2434a85ed146e18bc289c9d90f9e2992258ce5d0aca3bd2240c06508d727944e187cf13e910162d784ab080a377c032845d938e101e05389ce880b141c33f8ddf044227247d189d887c716dc72c42778c9a1d1a12dc25b04ee1c6c202846b0a2e14fc28a84070c5a0f8c729845c87c70f8c22ec2f10fed0f8e014854b05ce221c432848907c5101e203852b028a1202203c3870a32101c45884b1112d101e013861708f20fa420387650ec21b3c6ee851308ba240c24786391bc914ae17887f28a33009c3d8879f1b921e2c5d18513113d1456202846b0a29145e202846b0b4a145647b859d0c2a1c543cd87670e5e229a240c2f1103d11ae17888110ab21692202c2f10fee185c23c84071c9e41a2180c21105a109de12d82f105ce1ffc3ee84810fd9096e6ff825b04ee244435c8819060223f42d185590db10c0645580270052186c2cf85191b9e101213bc44d0872206445588c10e3618cc13b888f068e0c0413b888f05ca0bb4296886f107237b4818891a86031f543aa852d1b4d09de18088fd00520004172886f0b560e24295425b8e36096c13b88aa86030c043d785b08603165c38f427788d6214418087d50e4e09dc41c881905ca3fac437446b90320b946ef886e8603051448d82fb0d25096e38d888f0c6a145428b88c10602214412d88fd0a82244435c88ab0aea1ca43eb8277053620e448d862508d515d630d802700521b3c28c859f1031096e455862304b60a6c48d862b08d718e4331429b85f6403212dc3e7068e18cc3eb87d50fa637e439387551b9236ac13b883910320b94437825b0a5a1054208829b08d60fec827909511b114b625187728a5318e47cf446b87ce18cc2808fed1fb619cc46c846b123509de01380250582094c30f82768603223c38d85150a2e23041a386330c6a140431f9025107214a431186630d62246c3398db909461f543e9852d0eaa076c45583e70c3e10543da82e301ee09444378301057914a647e85410b4a244228bc6350e36223c28b89110d7212c433586e312360afc2fc86130c4a18b441c85290f4e2142294c027004a0bec12982770e4a35648378d5711b1145e31a871b111e16e43f285010a8223f431186e30d62246c339862d0e6a1f5c3e98dc91aae22ac46c83e9070e145c250846510a204c47fc88390c4e20642ba886e8a2f188c31e83410ee9145631a888f0e36009c01485171222163447e85970a2a1e4c6ac87890f622304294885109ea246c31687348b1b1c6c44786350a2e24442dc86230b1a1ac448d862d0eee23043a887359fa2278c4288e6511b1163628b89110dc6198c46086390c7e1ec448d88510f421f547e845178d72145c47e86230e46380c371891b0c7e230442887b105f6163228bc6b90a2e1e4c6ac87890f62230437185f90f4e14a442846358eb623f429f888f0e361ecc3c98d590f121ec4460863d096614a442881070eea0df47d845298f6223042dc86350a520d1481787351236236417d906e8f6714fc28bc0270052145c30d88aa8ef706cc0da80728eb714fc447871b0ab61564488875b10a218fc27a891b0eea23043bbc7b11b8236e23bac4b3020e410a27ac6b109e91d6e3ad877392361dc635890828eb71c6c44785b91fa21d463eb87791b86) (q (ReplayFast.packedGroup 6 0x31fa027c4e90ca2197c32d869d0d361a7c33d804f02520f8c22b8e4b022a09dc06c80bb021235547b58e80817704a422b834100ce1744771824f017604e40b0831c81773bdc2e8806707c60454094845706820d9477186a9049e04e40b28161090a02ec0b48287038207d4295871f0ba606b42ef8bdf02e203942d141ad840232042948c7a82d3036413e81d30c22007c1fb41399dee0f8c03385d11dc6093c3c4823f041e1dd208accb102ca2282027c4e91dc6194432f865b0d3a1a7c33d838f022a049422b837f068204e402787188273049432f865b035a19ac31a404f89d2019c2e88ee3049e1a7c34e865b0cbe1944355838f022a06543ce812508ae0d041bf83650b62076461581fb0c161c7c2e9804f0f260c9409c803b055504e677083d50271045627485db0d3e1a7432d865f0ca21aac1c78ee3207604540b383a31cf20a1208ac38f00ce3b8c2d48719022a1744127867b02ce02441d183a701ce35bc80e839f03b208ec61581fb1aca0d84146852b02d2080c05e87150f2628920b4c765063205a22edc4e90d3e1a741c7816a82d31c6c3bb876502d2176c63f438f80ce1744771824f0bde060c3cf8163038b090c02281c481070e3c041479f8f12090a3b9c19d0f3e067a142c2851b19182e0a489ad0211089e16c8149044d0aee0618243008a1644734428585760a12073c60d0c16039a08fc0d5023d1c7e18e871f0ee6321a3cfc12512e11dd60e0828684032f4418f8bd282e32f7c3ba820082df05c40bc816e8eeb0dd43dd4727824a03720fdc77503f632bc0ff8ce08e4b0c8c39247198e321c9a3cdc6150b010806190832319c10456100811486c30dec1b047939246290a3b3c5cd1c5d1c8e42583d510891b7e038805d0d1a060436f432582260c9238cc321062e33ea192c1190ecd0c6618c8792863b3c243918325063a33ea101c2030e3105a6610816918f902ee05d879a822b045460e810f18451c7e38f831d064a33fa393cc95062632322efc7270bbd1dd60fd87748e4f043408c8c530ba6316a05dc0bb0e4d1e6e39380bf016e2f523c9cc990ba63252146c36905191e2e3c58cfb18ba0a64665478b8f16316414a8c508f170a5c14e8cc68f1315fc7eb45df821a046462c40e781ce177a03dc40f01a601ea3bbcc470ba6312a3b9c31f0ec914ae01b852a8e371dcc61247158e360c9418e8c8a84070c9418e8c348403044c38a41fb840607ec1008777196d1dd63ba877783e23ca40fa477583fa081465947739842174c6134767985e174c61b476598fa174c648452b807600e462742098082082403945198a3214aa3adc57f043e39da3a8c0b9015a30322eec0bd0bb9045608a81130216312239ecbe3145e3032392c321185d02ae0558725007a01ca39acc7105ff0a945ee404f9906320463e8c211b2631b45f7811505fe013c379472f99120c8467147298d7618e481a42c385320b0a393c727016a02f45ed472797a202e464147258e4a1c9c05c80b317911c9e5ea80ad17e11c9605a80bd015e2f2a38cc719185d1c8e66e831b19cd0aae1558cda8e3f338418d8ce88e37314c18d8c548e330c6c61847158232043460f46eb807a030403945dd815e30322edc2971e3515962ee85650bb51b8626e8cf08db3338c644831b19d51b3e2e484aa8d670c8c18f8c928d2f07046bf8d828553048c15481088cff033c07e466b8a1615e43068e77051518d67638108800700ec00140dd81ba0422313c6ef05e5187e3118d6e8c2700dc01286c105131bdc14484568bdf04b47c145ed84e23a7a157c2af1f7902161dc8f690dd602122f5cc8f063e32120fac5eb0bda080c0fa8cc88bdb17ac66081f919c117ae0fb82050402330a2b8c2a70ae1003e01a83b906d2003a2d8c1250d5116be35483831ca1089e11380208b4731bc1178bce87bb0da41db83dc8b3f2fec1dc8cee845313841dd83b7180d03a611480e8886b0f542da859908ee28ac18a84348b1b0fac7169094839711343c141c98d5e1c8a025c6250a0e192477e400d81d61bcc36e871903960724025800c800f034c1b980068afb1cfc3704577819e38fa222c40d019e11122bac12d08ad15ce2e48ff08aa710ec3d484991acd151e2e78e2683df173c2a341c1838207ba287cd151972143c6854551807e0104159454b808208340394547815238ba1e9c57d0aee00f402183d28a57351c6a04529845e143c0a344638c7a118a28cc4d709aa34e2231d0470cc50f062bf85771fbd0a7e318829e84572874115854714e1051e295894d060a051a0d6cd551b1e06b20a3c73b130a386c6ef8146857709740e94147828e260c1e089850576154a1e0c14700ca260a15dcd53129a01942a5414792720aec4c28529130e18c417d8db50fa60bbc49382e7129a051c73589730262118c4b242bb9bfe0f044a68519129a0b9c15d8984878325e42948987127218c417d8db50fa61b0c1e082bb130a280c4b243c18a52261c49c863105f636d43ea872d124e3e4c16083c103b625e4294898705f615cc4ac83d519f50f0649c8529130e18c417d8db50faa1cb44938f9303b625e43eb87530b6617442a8865d044215cc4ac83d50936345471a81db047a08fc04a85c90782149c4c04551927214a44c3863105f636d43ea872d124e3e4c0ed85510ae708847d2455192f214a44c3893905f6) (ReplayFast.packedGroup 6 0x163204dc1f70585023e1b58444809318d4231402b8c660ec2000c001066e32c40158163011d00ae30683e104ce028c1f08267038a00ac32d809d008208140218367000200a4019803f00921a4436586ef0b0e3d040218041007e1834282850713760a2c56d8825106a20dc04d81e116ee1454575409d813a07f4133815b02ca0a1c29180e70bc90816189820503f22d2a189cb7703ee2d52073c3e104ce08dc0734287891a07f42c5860d02b61a9a0fec001066e32c4246826707c226ec306828b0bc21a92073cb7116460c4c590402b84ce0f8430685050a1600ac7578286805700ac0e280151fce0f8475d82670056000419b8cb100020cdc2c48579075a00cc0fe402b813a0f842ff85f704ce19944a785790d0e071400083370b123c8c1d6802b10a60494048815d01cd099e04e8267038a197c3308f3702ca11c2133c3e10a0a142c306826707f111c60008505178e2acc2948b4687f30f840e2812f1c663aec32f86611bbe15e42fb868700020cdc2828aed168e11c44cb8275136107f60ae81fc87c307141f0865f141d0f8636c8b3083fb00045988bad168e2bb458c8b7903fa189c36641c5838a283c0e283e10bee17fc4208666838b000419b85890af20eb40e28001066e0fe236cc32316d5071600083371962071400083370b1215e40ae83ac8d4f375435242679d5e360a0e2c1c50cba162c3068dd504ce000419b85790a16084473b4267891a1a9a0e2c5050bfe17dc331858b0c1a15e42858dd5038a099c35346bd8966047a353c60d1b061a96491879313351a8e2e7874c8d231a44590810f15e11a46086811915f1156e1dc855a8cff345c26f8d1a8ce7189430182591de110a6214811e8caf38f432b466b8c960ae20a6c227029a008232bcc9d18522fcc6268e4706623282001c1f9000519460128029187519260cb824c8c7302f47ca408599e233bc5fd8ced010a31c231ac5f30bf210c20e1c1c3076e0eec60240bb81763fba228c451089e01ca05dc555017518863188d788b07082c6d0400789be001a0a8c4c70e521a9a058c151016106a631981a88aa70f542a9455b86d2160a1a0c6230ab60d022e5c3eb0b95184e319863713ad182e2e48fb48a033a0c209cef70872104a240c5010901090610f82408aaf1e8c4db40dd834203740cf41e783ce155c7f745ef82463bc21aac6490d9e0d521cccc9f07323a621cbc3370c3d089635e830513f6032434840b18d7a02c41828de3044a0e5a1ccc0f71d450e5e1cc8397019200820ebc1d7028d17ae31b82570f6d176e2ed85ea873b33f462f829919990e6e1cd847b0739146610881d087370e6c52744d38bde146426945ef8a3232a22f4c0cd0595177e03b80791799020e11180828bb70c8c1908cde89a732b42698ca68b0b0c8c18b8cea852f0a5c2c245d383da0aca1d0c5a1074109060f582408b9716cc832846489b325a417289ec879313643c642cf859e0f222e0cf671e2a08fa2d8c5b1062a0c4c63e45b199160c7c63f44d98b9632a426c8ca68b47372c2f4459d8c7e0ae22cbc3870efa41ba2c9c43b181d1646362805e873f157c1cf438b8abe0e2a2a7c9df13f114ae69a8d4d0a4e335a1b3c00106e20d9c5cf44f38c96328a272c03d00860f2a270c5c10a21137629d8892899f348464d84d71a2d121e18486a4890319cc3168e3b1bd90e2e2d3855909ca024c1c5434988ea0d221e4c2cd00e50ebe1f48a2314590e9e083830b1ded0e862ce8146873f15647d484e4873b11d453b439b88ee28f21c5c38b075d031601e80c487170e2c7ff4231847208c429e43918f1e0e4465384d11a810e4626784dd19590e3e1c883c88693124c78743318f2e0d2437e43258e161c3437b8a471d8a03ea18ec0d31c7d0c6605e84868133044c04c42e1806a0b82175c10b0cfd039605a80e4813302d404c41438b22050a155c4950c5a395a146c3530a822812142c10b0c2509f6237889d11d611e446642778be64112137c191049909ae6758c57052e338a12ec189049b09bc36c41719a4e05c4676423f80f2120211dcbf31de62f5a114c4dd150d083e6a08edb19ed080e2e7905b1f5d080682d865683f736d46db824c83eb34141908ca483cb097414341d98b2e166c0a341c3838634a20e2c6210d0d02fe114854f09c102e605980bf17f502de05b80b919e1070e1de8c08838304bc22b41bf8b9a1a8a0d6cdfb0f4a1d9a0b8c5d31a4905a60b48cf882df058c7f94169998a149c677413b812606bc0b641358daa04d209cc6b30e5d045610881be8213137477040ef986631142e98c4081db34f467a85d31a95038e7888cf8809f18e40278f9e818b03140f240bb8aae01ca027c31101c6013c05d80ef0e4e131c6d240e3809e02a405d84c70cf606743b983cb01da3b1a05dc4f3098e15d4033864d0dbd013e027864d1fa5013e274804f01760f8c0ad8159075502ee02784e90cbe196c2d48ee301760a14291813d074902ee274804f0d3e1a6c34e865b0cbe1944355813f00ce05e40c785d11dc6093c2d4867b01c60574175813b063a07140c5839b06620e8430880bb0b25038e27486ab009e1a7c32d865f0ca204fc0338179031e1744771824f02de0c7434e869f0f3e062c34e869b0d3e19ec7268331073a038c30880bb838609ac148879301761c9478d871481771c7c2e987650626))) (q (ReplayFast.packedGroup 6 0xcec0438744807305a467880bd196a009c662803905062dbc67a86e11dc2043408d811318ae33cc61980d5059214240718ff30a4214e453c401b99c608640288211196a009c034807100da16b466280390026322467880bd03e2006c1418ee109ae137c67b8cf3083a070200dc06900b601c4086811b0226315c6798c3301aa0b2c00d40db82b231c2028c1df19f100766718013191201a4038806d0b5a331401c821919f22f7400e805101b633dc0c88c7101d2077e1ba8cf081d307c407240db99c6004c6448bdd016a084465a802700d201c403685ad198a00e410c8cf903e2036c67980e906e20db46768cef065e086410880710cb23e62074c1f119c6086467c806900e201b42d68cc50072084465a8027002632245ee80b501b633cc00e805105061b2c7708a4709a233d40748c710312056c62b8285186503a65ee80e91e9101466448051021a046c0898c5719e630cc0cb8189054e064c06a8cf718e2047c00d8bfb081233bc0b482ff077a15f41a640db82360ddc26a8ee0812f063c67b401d99d6004c6448bdd016a084465a802700d201c403685ad198a06e401c821919f207c41418b6f003a315c086829d03ba1b4c38e86c10dfe0ddc1b88f5519e633b41648c32803b07c4034807100da16b410c8211196a33140dc8027002632245ee8ceb012e2fec0c38c71003a046c0898cf31866035417f86db0e4207740ef8291003605a200ec1f100d201c403685ad0432084465a8cc50372009c0098c8919d6025c5fd818718e202d467c801d0db60a9200ec0390e4217f414081dd03be0ddc67782910a4a00746794097816a331401c8cf900ea025c373872103ba077c148829d0a4a05a462b801d19e6046c39b40138422004c0ba815517f62f7407481a6802731c40448c57042232d4034807100da16b4662801318661b5c13a80e91e3603ac0b1829d0dda33d46758703030a060467b8bfb08b608fa009cc710506036c1088cb5004e01a4038806d0b5a33140dc803900b605840af8cf517ba03a403b8d6b05aa1a94169851700261c2419486dd044e144c0c08bfa85ab09b475289610e2611647c0417386ba33da06dc08918ae034c067850b18e102260be817b17f6036c6198ceb02e605fc6388cf701a201e416a81330e121ba404483bb19e1036e0be8ceb02a631c40bd817f17f633dc0b0815f19ea2f7422d80ad05aa036c38486e91ecd0a0e2ac828319e6046c0d88c888507156421a8c5716de06c464481190226338c61980d5050615640d88c890232338c21a8c57022630cc06a85710b090a0e210841b05051566244843518ae06c42ac8c71031613e22acc4890362322467a843518ae33c427c80bd04521c2c33781951ece2fea294c1930b0910d60d884890869142e0a98c328a0f05545ee44f382a631c221ac4fd1912043467a8cf109f208a4385870d0dee291c377843518e2063c5fd8f8517ba056461980cf01d63d547ab826d04ea0a446718cb5025e0c0221acc89021a132c7988bdd1912132c67880bd088626ac5fd84f901ee00f4060819919d609ac14e8cc50416178a005ccf519e6136c08d84f302b230cc1fe843517f602bc7b98d9518ae002c678818b063233da21ac18f030e33dc62b840b086913ce67a8cf309b6046c5ee80b503561c34523850719ee13cc7c28bfa8a0f2f74679811b19ea136c05a81ab0e1a291c0c78eef17f513ce0c38c5708160c92144c2890e15109e2798cb4883302f46784407986605645ee43c786e60da41b78cf319de33b41e3841d0af50ebe268905287171d447ac873c8703109c5f4426784e23c6a0e5c6b90b4a15842af8267089a072c259846b0ef5099e35c8dff0702169429f83af0832122c27d84550872169c2448093036211fc1c5907d073e41ac1d4848f070a032417a83050726141413382e51039099e2838267080e243c4528e5311a5141e45c88c91aba2262203c5b90f620d1c3d087b90faa0fac51f83e7080d1416271889289f706c471444e385ce21621d7c3af083316942ac86b90912138a1d7c63f0b4a1ae427d84190a0a00fc02084891c5241ac33086550aa20ae412c83af20f5141620c85a50ac21ae404984890bc510666ff815502be376474386a4882f106420b8df289e735fc0de8da11f69123616a870e85332fe414c8bea81b30364772851e81330eec04c446b807e35d208ac46b0c461484809827902290fb61f6901d13d10c1e11083071fb911c6817804e87db0b944b1426987da09a46dd446188ee1182231c3d5069110a62cc858085630ac421444458c5e23fc24f83eb0f810b0e09882c2886b0444067879707fa3b2215ac5fb05690fc609f901485170fc40f5828a884b0bc44a444079d2a272a1fcc11f1b190006000867287c300042f743b180023bc21d7c0010e8d03d600080f4875b00042b7438f8002378a13cc00104f10a0e000828286cf0004212433980023a3206cc00101b10c9e000861086270afc193414d85b20532161c49f0b950aee23b85a2854711d41d7428b89ca0e3a0f0c07103c10a1e08384f2814701bc051409b821e026a024c44f0091099e317861284831724120420185460ce20f3c5c903cd01560148054808b01141004205892610d20fec6370e81018e08d8062801f02cc00741e180b6101a0e2c6330ed5039e06582ba814701c42d7409d893a) (q (ReplayFast.packedGroup 6 0x338c100806d19e6046c02a406d81aa142407082af064d015626a9052807700e4014801b026202540cf824d056203545b782010552108c2158326807300a400d8c89137a1b9c3788c3302263a3c1368039049a048c7bc4039803632244de8c3302261b9c3788e8f04da00a400982ad051e338c3668cb51b2e055c6bf4029803632244de86e50daa1b9c3788079005230cc08980d11d1e0b8c0994029812a08f41858cc5003632244de86e50daa1b9c38b8079015e008c671801f04f609b4312827f196a3a940148c5701a60b940994029803632245b7811f032e10241b383ad19ee33bc67984d506d6018a011c01b0642322200fc12700260b4200ec10d1d65006e00d8cf70306061411e801d0812022462b801b19ee05e463880d3030a060c5fd803700260a0c014801f036e09040f481bd03de32d41b1802719de103467980230ae900a602080130d5a00740448c57003633dc0bc8c7101a6060c5fd8185006e004c1b2803919e604442068cef06fa0de46788cf919da02e40148f670dce1bec7d68fb701f2338c0ff82910b0632d43ad82428073006c67b81850306004c0d6801d081205e46388bfb00f2022462b80d305060dec6788cef04063da426486e508b204d2011c07906fe33c46768f690656386200ec08918ae006c67b817918e2034c00e8cf3042e1bf437486f90dde060c5fd8563015a2f7200ec01b19ee05e40c1806d0026007402186ac803b006c67b818319e202e40448c5702f231c4069818519d62fec1418b6f19de021401c836900aa0cc437e8c33052e0b24671401b8112315c009801b19e604b40118c7100762fec01e80c30d5201cc6788cef06fe103c6768f710e961cfc3c38701003a1e5c76e403b803633cc0448c57002600ec2078cef00860dec356403b812a008c00d8cf3007601b61bf837b010900ee00986ad0046022462b8c7101a6006c6798283008633bc1de80550dfa1e5c0368c3319c600ec0e040558dd23da4678403b8112010c2478277004631c4141816119ea04dc22d8881119a0f4c342846e8047142c0ba8bfb19e20eec05c801b19e604b40448c5700260a0c08580cf07ba33bc021837b0d52031c5ee8f750dce1bec07d840900cd006e0118c7102a6006a011c08918ae102c06982170df2291c37786d5015a2f7403b8087026606045fd82e50a25006e0448c571866045c6784013802602240714013804600ec6198013003633cc08e805518e205dc0c48191031a322462b8cf717f6102c26a80af016f29542bb403b80360154638803b1912056c005403b80aa13ca00dc05518e2004c00d8bdd02aa0afc09c401b8036004c05b841f18ae038c087803a81c7315c02a8c7100260afc0bb815304d6099c619403b803602dc20e8cf700aa31c4644803b031a2fec03ac075063233c205bc2831dc5015600d8013050601540718c890112315c08780b702be05845ee8cf500ee0394074c3e307550396204841d0e0e116c67b40e380260afc0d28138816f0a0c6198ee3081217b202ac013057e015462b8089027101560098cf3057e04e4069811d016e1be407d82970816015205bca470dde1b540568bdd1f0a2fec0c08086815b058c0af8cf51d5630ca04bc3a319e218e4676405580aa33aa043cceb0112315c03b848c80f701dc1ae406d8112315c087829701f633ac2078055830a33da01dc1a50047004c15f824c803733bc00982bf0036008c044803b04ba31c201dc0891912004c08c8cf5057e00ec02a84d10c9233da02ac089191206ac38587110cde1d746788f691ede2fec0ca8cf68077022464480af17f6064c1264023803633d46778c570046322401d8c7100aa33dc268841906bd015600982bf19ea322401d8c7100aa2fec0cc824c80ab315c05780550dc23dea02acc57050610242068ee319e500ee62b8013057e00ec1378cf6807732240058013021e0afc207803b17f60634126403b99ea01b40388283015e0ebc1448325080d008e0098c57021e33bc15f802317f600ec638817702f209ac67b840f077a03fc37e86e91eea141a01dc02317f6315c00d8cf519de004c06980790076061467582970df21b54246403b97f601e40098c57021e05ca011c01318ae043c00d8cf519de0afc0c1818102ea33dc1358c71081e03fc380873919e2007601c84a4803733bc01d801303e2006c5ee8023003a32240448c57021e33c405b83691bd61b0402a86fd0cde31c47b480d317f60a5c0c08cea80ab004c0448c57021e0afc0f8817502ee05e45fd826b19ee02b417083bd0489007600d8bdd002607c408c8cf1016a008c677803b06d203947738c710cde00747f48f7509ae025c5fd401d99de167c1db8096803733bc01d8013057e07c41d18cf119da0dbc01480551912046405e801b003a1b0465a859f076e1b4c109820719ee33140b48199032a09ac0f1405599de0cac009808918ae043c01c801d0172060c0ba8cf700f631c201cccef0b3e0edc0c18cf6803733bc195802906de00ec00981f100da01a40388119017a0bcc36087050da6408c67c854b198a06e400e801b0b3d007601d836f005207c43608749097201b403882831efa3fa402a8a088037004c0f8899d03ba315c14a819319d5004e0f8806d00d201c467185ad042208646628cb519f206e40098c89003a014400d8cef00720e8c67680e30656) (ReplayFast.packedGroup 6 0xac018890c80ef1cec03b8fc511b901de03b8fc5113501de39d806d00b2010c01e805d0c2e01dc265847b00361214470849b010622e422b85928107010c020803f08d618f432d865f16b23ee401d83e50c1e234c335848100a2212466882931a0501de03b8fc5119901de01e803f00ee06c40ce813f00f70b9c4304077807a00fc0d88dc680eb010c01f8fb080db00f402183cb112600f402183cb00c5015602a887880c70bc43fa4055807a00fc02a887d1ac612d444081a51b8d015602180310b7e2224155888080a70bd40664051808200f42938bf70772334a01dc043007a34cc60b83b91a7d00e631d86ce806f22fc25d88d6806b22fc21d88a880530b1c2ce4027808601042de8fc2803f16d4795401d8b56187a00dc1c30c85004e32385c709563a2c1c18dd1041a004c8398125014201ca009c5c7082d002e0a2800a8023189412f832680170c440a84009898e21a2003c0910105000e00582e700160bc4004800317e6001c0aa8e7d0fe1002e0018bf3000e00240b1862902aa002c73e887280170b940018bf3000e00240b18629103900260018bf3000e057c5f3804117f200fc5f580090dae2fd402d801703a100260018bf3000e057c5f3801317fa005c28c8bf51ad609d4178883c800f000c5f9800702a62fb42ef8bcd00262ff40208bf9001209b413f808b17e900262c38007979a004c5fe8043180e01045fc803f17d6016400b8be700162fd4003800917ca07546be8c1b0a4e0c04800883705de2432004c01900ba0d0c5f3803f17d609b407586f30f0a01045fc800b17ea042c0018bf30086301c02d80090a1a146c60d81f90a4e0db42588549000a00362e88998800f00fc5f5804117f22f340058bf500ae005c02d800704da003411681d3000a14741274007807e2fac0208bf900162fd40038be4801b00fc5f58bcd01d61bcc36e838a801708bc36b4007807e2fac00b805b0a1a001c00e4003802e016c001801d00162f9c0018586801701045fc81f3004e00fc5f5810d0086301c00580110de5000e2ee826d007e2fac00d8be701d61bcc3a18025021a004c5fe8043180e01045fc80190006306c00f8bf51d9a300c014850d001a0cf2014c0170241007e136803f17d6006c5f380eb0de600940868043180e01045fc81f300230044606401b84da004c5fe804117f209fc5fa85dd00362f3411789a70e2e1b6c046401b8bba01045fc801317fa09fc5fa81f3004e00fc5f5810d0086301c0048165182a30341b481088027010401f8beb0532006c00f802900262f9a014c03500522f3400d8041007e0a645f5810f0086301c0a9816117da30542ef807b01a6306407e86f90daa12340c28c00806b057c014c32117e5008e18f80048037006c00fc26d002e016c2c38be704e600760e88bf48037006c01f8beb00822fe400e8731013500760218c07181a0da4020803f05321f845f5840f183210346088bf903ee043c00480111bd62fcc275884b07ae0f6c42284e1109d006e6068043180e00fc02082bf05662fac2078c1917f207dc087863f01360ae439882590fbe00440c28bf2802736a4175400d87fe1984608400b84ea03aa003c22f04ea0032002ccf1000e008c523801b19121cd40098cf306e6006c64484df000e2f7405a801d18ae00145fd818f19ee102c0314007800e00145fd801319e6007462b840b19ee066400f4007802633cc00d8c89003a315c0058c71000e33c2005c0290e021d3c37e801319e6006c644801d18ae043401b800517f6063c0058cf7012e135402984468053007462b801b19121e5c18e80db1865008e00e8c570e1a004c679801b1912043467880bd1f21004e00d8c89000a2fec0098cf109ae00a2009ccf10036322400e8c57021a02f40118c33016e007462b80231866006c64480bd000a2fec01a818d19d60c6c671812f002633dc0868283081e33bc0d5837b051100d60098cf7003a315c0118c330036322405e828318e22884221835f1ef633bc204837b03820b046714013803a315c00d8c89017a043401b800517f6004c141818f03320f1c6388ceb01be0c6c2218f7b0e22338c148829d08121984033812f198a33e43548261084d008e00d8c89000a2fec011802999ee06642c24023800a2fec00d8c89004631c40c68584804704a400d8c89003a315c0868023003a315c0028bfb0036322400980c10dd61aa41bf8cef19da103c7b883d10639008e7988bdc803b006c64480050a522fea002c01b19120074638801f0312315c086819119ee00140ae807517b9001600d8c89003a31c400f818918ae04340c88cf7000a02bc1418cf5075e1c2c38686f70dde008c0ac8cf118660f7428a857719de338c204837b0381008e00d8c89003a31c400f819119ee062462b810d19ea0ebc3868a47015e3bbc5ee401f803616146444005803a31c400d8c89000a33dc0c88584800b006c6448cf30236135400e8c71001605740028bdc803b04c400d8c89012a2db45b489bd0dce1b9437886fb0daa00a40ed803918ae066c086831d003a0bd431b801f18663b2c747852d047d007e00f802319c5007e00d8c89137a1b9c37d803918ae0074148810d0cde02bc01a801f025609fc65a80270076198467c805103fe1b0201dc01b191233cc26f8cf0807300a400d8c89137a19bc3858b6f007200ec0cb8cf70046)))) (q (q (ReplayFast.packedGroup 6 0x200a036c2f1104500d6242838d0fa200d2031c68108e609f425e8185006b050433e805900ae006402e85a7071a38941d485f90c02115c1cf83430cd203640b5402f803a00dc3408015003600bc01a827d02f2389430782db1c4500d600d801d006e005434086bb006a006c00e8037002a1a0435d8075091e12fc25e807700c6010c018803d056e0be403687c31ab237b46dc88bc80db396c178806d0fe101de00d801d006e005401784bd097e116434086bb00ea05e40218031007a00fc48788c9112a0d1c6318c051a5231dc05985c080eb121401ac0430062123c29d803500ea238444a88b50a660bc4173806d10ed01d63168ded05ce1f4c3618e5b05e201b44308e5710b901b600b805b1aa607440eb403585e2203a017c0430d021aec018802f0eda050409f803505ce0d4a01ac131091e00d401cc2e710ed00d61738ded08c22182017c76d027e0b9c431401580361304357801b0d361a7c2e2867b006e1a0400e848f00b2016c262800b006a194c32f865d00720a4416890310a0a00bc00a88e71212235c03a88be802b1a0400a801900ba16642da827d07ee09e47cc811500da396c28787cb0ef20c542ec40398036123c00e80370d3e1abc26280350ca61a04005869b00ae00fc02e8039108a3bdc2f48339104e0ba442c40398036123c00e80370d3e1abc26280350ca61a6c02b803f00ba00e44248ef70bd20ce441682e910c100e62e2803f0072242445e88e3109a10a477b8619106d00e601c8057007e017403a884b1dee17a419c882f05d2218a03ac3470c6616e41c3803308ee1cac84a809d0f021b14220843f0ea637e43e683bf0f62396c1ea83d703f21f8c2a640358d02002c2e280430aa200d44278847108a213442588490e460d1c1f582051a1900d6340800b0b8a010401f878b005e0bbc41390310a0900be01a8075005e22fc1ea88ba80eb23341ea88d6806b24241ea88e2805f00bc1a3863707aa11dc01a809c80a703248404051808200f42e18246806f1cec01b801d0036245447580510b8a1a7448684c111ba014c00584c511262314368843b115d014e021803d07aa14444494051803a1aea01bc01d00361ad4357802b915e24840218031121a18b4475848f0056231429d88931af212f446e402b9bda1f543aa843b0352137200ec01b005618ac24784ed09d2139c35b86b9003a245401b84ad11ad00de6f687d30a0622a200ec48f1bda1f5c6fc8037003a014425b889280a31ec425988c4803b123c25688dd0a4a096c021803d003a11a4449401d8a82240429f88af07d2006402e8623003a3e6419b8ded0fa637240198015070e28ac232813100a223144f58ee502d501462a185451bda1f543aa87d71bf21d4c2db862d068e06a4814841507860f64196843d07f6034c03c86cb090206ec35f40378b32123c6f687d70ef237e42db80370bae071c02987b1091e1fec3fe84a700a1014e3fa82490086010401e86a2806f00dc2418062806f123c01b8039094e014a036c05900ae016c02e88a30a62233a029c5990076014629882f1100500e617887fc806f150429f82ef006e40946f687d71bf240a41a387d5007200ee17887fa807307f417887ea806f005c02d88350c4616ac0e8851e805700ac00d86b10d6e00dc01c8889121a12a425788d3117a358c45240378086010444a890f0b8e39c2015c01b00721adc35c890d1212166424788a50a6212b4469401b80561ac401e80430796006c39d8893005640bc2718015007a0c2409f83030345006e0158043007e006c0288053092e00dc217803b117100de02884971f4211c401b40538056006c39d805100a601b41ea8075009e12ec16e807b11b901d60218d2b007a302c01f8381085e303c088840d1172421c0a08c7880db0164021803d00ba235c25d8457006a303a029c6af00550146466803b8282014a00dc02b0036124c24e902f1175006e01585c50e76010c01e806d0036303c03a83d51a560d2432d88a500a200ea03acfa1122a196c45486170a6214cc1518595072e23ea00dc73b005601d40368043007e10e4217801b0d5e22fa00dc043007a1cec01f8439085e231423b801b0056171445e838107aa1664695853100a2023c01d8bc50cba05840fa407580da00f4021803f0702102403a83d5009e10cc695407580da01d423b8fa1122901d61f584090b8a42543bf87550d5e24241a38633006a1042036c8eb1f4200be1f6802f11cd014e1888f2080571cec03680770056014c03a80830576358c1f64083893a23c42048059008600f402e84570b2622d203ac0530e7601dc015806d00ea23c4464849308ee11ac21c88b50c2e14cc15189c1120e0cdc22f407580a61cec03b802b00da01d402188bb08ee1eac45f88990062394c31688bc80eb01dc39d806d005612840218041007e11ac03a84731b96196c31e865f1f722d641f2860f1abe0ae4318862d109901d601e80430e7601b403b805308b209f400d40538e7601dc015806d008600fc0298fb1008600f4244801b08f22262029c73b00ee01b4315849d070e00f401f8db90fa637240d88f1f033900ae0368387007a00fc490802b00ea231435c891503620b0c0ce402b915e2484475802b145a35e4462863d0d8a18c45ac805f00a62152015c8eb124212841c380431b720fac3e98dc908ca04c479082f50d76) (q (ReplayFast.packedGroup 6 0x1cec54d40c98e76264a063c73b1419030e39d8a2881831cec53b40bf8e7624a205ec73b12ed02ee39d896c81731cec4ae40b78e7625f2059c73b12a502c639d898a815f1cec4c740ad8e76293a055c73b12d1029e39d89ec81471cec50c408d8e764102021c73b19b100c63588de6802724c439d8013006224dc49f847908fe24d201cc73b127e004c01889371aae24d423c893080271cec49f80431282023449e8599006224dc05389331aae24d46e6892f002612bc49d806300721f0c6ac869305ea02a482f8de1036a06cc05183cb04120f1201cc73b127e023401c893c814f1cec49f80431282023449e80a7125e02ac6dc40a78e7624fc046893d014e02ae3e986c3007300e483440a780862504046893d20c63eec49a4013802637441ac84af0515023601881cb126d010e0188771126d00c6018902f011900c605389330062159c49a40398c2e24c2018c9310e7600e449e8941092a24fc23b80a71266140c72b87d30c5a117449d82f500620d5c02182e7125900e639d8941092a24fc23b80a712661eac49789311cae18b401c893a814f1cec4a0893f0c5e029c0558940814f24d482c8930811b023449e8009014d0236004892f0e7624cc49f81c90742023430a85810f8e24d2055c0ab1f7624ba055c9310e7624fc6dc87d30d861f543b1861708f63bd42018595066e0e3470f40a7925e1cec49f893100c240e204cc73b0131029639d86a48147112c1a890a502f610ba04bc591145900661858dd303d2006409e80a51aed00b63b487551b921f543ca856d0059024604b809080db01b40a34051887601443ea40a1824a0ec203fc3e70c3601fa036c2f105ca0bb439d8a051fd626c2023c047006a01b42a7409d827a026e0528006801711b4355800a8133136417382f11289025e15f83210b6102462d88317191501be27b865f09f101ae2aa806f00d617243058041069e07ac00b408f81e2059a000c00107f102360a3901d05ca26fa041c44d0105022e61c8275197500ae015904d193e087c11182650c0d02263b087631ab21f2472a4087824e3542042c43b0c5e12540a784450ed215b4846408383621e0a040c53d06b614da024c049007901fe33b85ea80f70b4c2ab402b861600aa025c259009501e626b809880ef06c41f8406980d20782000c609000101d603580a2807719f401d40738be60ad2036c4951e01013626d8f7b009a01fa015c5c903da327c826824706ae029401540658c7a32aa031c44d1d51012e0258ed7193e41341aa833506b501761fa801680870524021405b827e0892009c4af00263c1202cc5f31a5d015e5168f3f003d015676b865d0ba5014e3de805e80a31d540d4404582820112027c55d039e3b3a009c4af06b2004a008c4e709e213bc754400380060042022c00304d1010e001814c8083000c05d403f8006114201ec003059d00ee00180448073000c053403780061ab201ac003010100ce001868c805f000c345402b80061a22013c0030c81009600183a48043000c0a1401d8006181200dc00305bd006600185f4802f000c010401580e6000e00a801700060064015801a8033006400a801700360074012859900ae016c1278027000a092c4038d871005009600a80170036015c02d824f000a092c6b5881c803b005400b8043007a006c01380bf0032015c020805b090a12f41278005047a16a412581850792201a00cc015002e006c02b801900b60174244801d049e001412580251c822072015c05700b6093c411824b0009009e02b8043007a016c1278005049611a43fa402580ae016c3c48ff3089100762448015036213f4173901d0725006e00d8d6b1229006e17888168007005c00a80030ee2006c012801d1119009635084c5004a13140278043007e06142638c611a22296468d4025809e0094013803d007e0c440cd402789a60f2402c8043007a00fc02d805d02ba056c0c880ab0cfe195a001c015002e006c021803d00060c440154025910a007626384e480370bd402b8041007a016c0a540178036007400b8ab5008600f4029889501920f041c782f910b1005e00e801b0ba20054021803d0006345c6888369002e009c61c4017802e09b400d80151a2e010c6888369007a000c059803f18c200742e880eb0de61d741ef40178036005468b80431a2200f400180b30082333c01f8c610ba200cc00b805b0b0e30e4012810b0ab607cc0e88cba804f02cc1ef87570eb219bc5238eb11f0a31d40ac8be0803b009c00d8015008600f4001802b01920f041c78ab5003a019417c8872804f006c00a802f156a00f40018043005602fc24783b5006a06c4256876d026204fc028821b004e0e4c71440278ce20be446488e110460bdc1c38f1d0b42215c3c09007004e243a01ac4c9007e00f40a0819b034a0f04058803905f2217c43184b510b900be01e8043017e12cc33c803d0006010c01580bf097a03241e0838f005e23c417c8862805f00e401782f910c100be6c385a11c4100ae68b83b91a21007600a8d6b1241006e188801b060a208c172887680370054021803d00360f2c05f8d6b1126072c01e804307960154442401b8d1e00546b581cb00561a3c0e58034802b006c00e80370d02005435d802f006b061401a806305ea010c018848f0a7601b401d87d31bda1b24444403b80761b0c30b85031ce6) (ReplayFast.packedGroup 6 0x34643968feb036204fc06d8c9718e6094c74b83950099006625981b10616006200ec2fb060a3482005c01b0182001c00580cf0942124c066803101c9002e00e801b0016033408780218106001a00ec00b019a006c0878007089a04740d89084800f00cc09f803901a60074066800709ea0392003c01d019a001c81f80c0800f00e4069801d019a19147cf801d019a002c067803901a60c3c202849107d619ec0038ef71aaa012c07b81db004226d2003c09b000e0074066803901a60c3403380c70016033c1c3830f080a12441f586750052065402a803b136900a600e80cd0b9a00e406982630016033c187819b01ee04040818029136a07b464f8041047a091c2bd857f066500a601c80d3080a18cc2dc80210052076c3298072800f0074066803901a60c34187817f030601544da8007007700ec329805880770074066800b019e16e420286330072034c131845900ce031c1c3830f07d619d4322802904ca0af40ed8119025500a606d8255015e087400b8f2501a2187401d401d880a012424c801d0d1e132c07e80290072034c03080c1097e0c2c69040618072034c347804909963764202862f0932007434a87d50eaa03f41f5830b0a020292024c03901a60c2c0728e6100530074202862f019e16ec251869900c21f543aa8067018e0124014406780723764069401d80720be400e406183b6101401c80d30b1e07b44da40298072034c20282e301b6096405683e7082a03dc01440498072034c2028345068e327c4da403b89fe17c201cc03300720334057903105da036a01cc03304420c1401c84050036030424f868f0c6e03f417d86951a421f54264872d020a076c5998de901b500e6202801b0182127c0198637036204fc03b83051cfa397c06780db04a2180c2dd829b070e0b0417d87d70faa1d4c3968f930542076c07b819b012a0f0c1a283471fea26d200dc01b0067031c011c2e5015d00861a385b9038900760698dd9018d006612c8287020e192c6e9801904160b140d084370862027c354400f803a326c1908d01001e00840ac815b04fe2f847e780331a3e326c0c781871a42318403e89b30e19008600e8c9b001e09b461c8113004205745f080b50046318407586ed0dde19bc38681ab0ac630040c784ce8047326c0c581871a42300403c8d16804330e468f800f1aa6007464d826d006a0084630818b09f20e440464021822603ac377870d0452345a00ec15517c205e40ba8d2118023ddc68b400f803a054c007401d99360c846808087001f029461c82d91aa60074680832104e2326c0aa800f006a3efc7e780be803b003c6a982d9006a08540e8808b017e3f3c3c885a700420e3a007c00500462f84116801d0b0a326c0078d1b00723484019817b02ea318463a840b022208d446880d680732f840c18033834e3002011c01d0b0a326c0078d1b000a00d40b1815f02aa347c61c8c7507fa3aac37686f50cde1d7c0118d210306415c6004023899a116c23e401d80463402007c1b1001e113c0908074801f197c330800f0bce169c065801d1c3a0dfc030400f81d2197c3308039001e019c771857506fe121400d824f013203bc0b8840101d9003e0968ee3001e0b446ef80a4801f019c2ba837f00c23b8c01d80390066197c330800f058e093c71781ef030608ac107403b8c9e012201cc64f007600e4024c661025a019c77185750d520dfc03085348077003c0338ee30aea0dfc7e28141090a01840c1824f007500e6019800f025a00e41c480a900d2173c2a386a90f7e039a01cc9890cbe0d8411584c91a6a00d42028347019d00ce32f864f037e003e32f80750c4a06040d7818502fa022402480e90cc200f4038837f06f600cc16380390d2e19440078fc50455003e66b8c1918d6310c6a6852b1a8234d40fc810b001d012603a81af030a05f40244089830a1a8203ad01d014901860b783b280bb013c00a4035a03a00d201cc63b0aaa01d4331403585e20b9c01a894b08fe0b9c178808912a2026430b806112aa166402e811f08f2358c3418eb50f8635647e8812e806b248c17882e70112254404c859900c225541f78a031d6a1f0c6ac8fd1007203d401a811e825f00d401c408985ce0bc404c80891d6a072c4a5856705ce0bc40448eb500c2255402e90590c5a18c41a987990071022617382f10112072c4a5408980c20b9c17889550c5e185c23d8499096a022418b84031cf60cdc28e83a080c3018417882e712a204bc17882e7001240fc4a5805d12861abc0e484670742051c3cd8946825f018417882e709162542030c2e705e201843b8894a80c30264173859905e200244a1852f00c2017469b8eb480ff13fc03f40df892a126406f412b86964252094c1a906a504966eb802e823f25244a28f031285000608f8d8d0002049480940e98362057c0b080e8811b023406c41278876118a02ec2e70849000e33e805d0005048e091894b05e20362091c2e7011904861668036823b1cec21640658e76019208dc73b108501ee39d807a82331cec1cd41178e760a3208ac73b14b9043e39d8732821b1cec61e41098e7619b207fc73b0f4503f639d86ba81f71cec4e240f98e76279a072c73b1509038e39d89f681c31cec4fe40df8e76295a06dc73b1371036639d8a0081ab1cec50840d38e762762068c73b1521033e39d8a36819b))) (q (ReplayFast.packedGroup 6 0x1b1480e803900220e141a28547001d005617280ba8027001401a901d00860382005c00b01f2038404b80a6800b0004002400d806a002e00582e50002001c006400f85ca00d400f8098800703fc006800300f5003600180d48017000c06440098002001c09140058282009a001c0010622008a000c0350002002400180210362005405d80250076003405982e3017e002c17c85b308fe02f447f87d50eaa18bc24f83e9009240ac05c801b0262001400982591aaa0e640ed858f0161001603f805900d9000600082e51bbe00040048003004206c400a847f004a00ec2d98035000a038c07087d70faa0f9c317849f0ef21d546e1853f014a002c2099024800300240018021006a0b9480e80010149001607088ff01c5000e01a8005000613ec05b82e5001a0362002c439002e007416982f9014a003c5c2801905a6000c09182d30106001200cc2d3004a00d40258037003211fc01a8042806f000c091401985f216cc00c810d1b661f543aa803705ca02ec24f81a9205602e201bc2e5016100762d9803500060024012800d014a0364000847f00320384071849f11fe11143ea834520561d5464f812901f1005e01a8009002e003406a4017801200d401b4003801200d400e82d3022a007401280350006005c17c84cb021230fc018c7d31b9200ae172801f817228b405e4017803a0be416980090996008401a800f01520b9400b8d1680073eec00e80350062007417c85b305a600242658025006a0f5424d86c90fae1de46d8801f08e6415471280a5009a18041f9809d000617240f58080803f154c2b380ba803b002401a800d01aa132c01280b3014a007c3d68d590f523f4407180fb01ea00ac00e401f8b36092c00f80f91f760e242e780a901c237841e684c3068a0044071400d801a01d201cc3e9092a11d40294009804a00d41838009207e00e407c80e10ee20364093902f01c500e61838771024600d40128009007200c481f902f0086015c093859b017500e601a903f0012009412580b9017a40bc09380ba80630b9405c402f85ca02aa012c075001a026200ec0470ba900360068d52801f00340524005806a02940d88e290ee20004052800d00f62e1464d86250b0a0c840078d01059a193c1f0803903350006006862501aa02cc07d80ff0b36092c31881fb0a7e06c4000800519362e14714800f003a0c84680864f0dc6114c06280a1033500060d8853f01aa03ec31880ff014e012400a80e307ce000425b84ad01f2038400d8fd5026205b40b580f101e61af4012819b022e01ac0f386ea800306c400a80e301fe03ec7e28ea900de038422a80010122127c06e8233073900562598062801b00d4005c00b06220bd4312800d060a0c2c05980fb0b36092c3188f1903f61f6c29f86c7002a00bc01084b300c601040d28312805f0c1400685b301660bd418580fb1e321f5c3bc8db10b36092c31881fb0a7e18940028239010618f402080d90cc60b341ea803f01f2130c1e7401580160c14188800d0b6602cc17a830b01f63c643eb87791b621f543aa863101c600bc0d88489002900be059824b0042036400283d50932029c11b80f9029e0d142344015860a002c0718311001a16cc05982f5061603ec2cd824b0c6207ec29f801509f213dc03784390c9a148c23f80e1093e11142ed83451faa00941188116802b14fc182819102d603c4079809b0276009408b81e700d60052006c30501a9002e18882f505a600d40058021061600bc0028237001a04541728017816e02ac1ea80b91f763b4c23480bd09860d1400880ba801b00840028625006e16cc17280131e321f5c3bc85d90aca15a42ca81d90a7e0bf428f8d6f009e04c401881cd067e0034047809b002d00de17280c8805f0c440058021006a0c2c01783b51f7602a412580c9016e02ac00980bd0ad6186c0a385ab0682013c01b83230d6608ec049803c805f092418582f5005e159c7e28e250282123c0cc860107e6026c00182410496013606480b7015602e405d80b100a230fa017c24b019202dc05580130172188405e400b85ca00d4005847f0179002e026803506220324055805b05ea3c6412b87d5005e020c05d807f05ae051c0988489068204ec01e800a805f0bd401a83110192016c31882571e321f4c0d887d50e5a02ac33b804900160afc32e829f03b601547ea861b00de051c0c88fcd0049002e0648f190fae1de43ea85b30a46017429f85d70b2a07646eb800b03ca00ba02ec2570192189402080bb00fe0b5c0a381310136009202dc0ab05ea032418580131e321f4c3ea872d04ae18c412485b30cee0c7c0d8829f03b611fc02183e900aa186c0a3805b0262122402c405b8c62006c17e80b9043641da02cc16b01e616ac1a0813b00b901561f48fdb1cda13fc0588573028d01361858012800f016c00340498ba20472020c5d100c900ee2e8811a807317447ec40338396001a013c027000d00c62e88fc080531e640034023956a001a010c5d101f900762e88d4e803712842cb401188ea0212005c5ab039a0492003c0350066001c6ef80d30022039400d80c10016131426180cd019e18c46bc80ac8017001c008800b205e03f2005c0071bbe034c0058487003a0332008c023018e001c010844d0d620334008800b0036030420484b31bbe0c140698e950c620bec3ea8d1d1702) (q (ReplayFast.packedGroup 2 0x4600680090186028c02f86c50055003e7538005800200140068009006a037c80e8013001e000c17c8029014e038c086835308ea35e4016814f0b6e391407c8345070a151a007c013000a0034004803501be407402f876f001e029c00580e3071235ec2a3400f806a00bc01a8013001a0014004801500be) (ReplayFast.packedGroup 1 0x1006600040038035001e0294002863d008a000c00283a70149000e0048003001600bc0048003001a002c008803120fd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22762 : (runProg 6 (evenMask 217) (s22762,get4 s22762 0) p22762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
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
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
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
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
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
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h64 h78 h79 h86 h87 h96 h102 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s22762 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4158 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z987 4),Z5570,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2154,(R Z7008 u64 64),Z2154,Z2154⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z218 65),Z4524,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1329,Z5845,Z1329,Z1329⟩,⟨(R u78 Z2378 78),Z7426,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3158⟩,⟨⟨(R u79 Z525 79),Z4688,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u79 Z1591 79),Z6214,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7704 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3430⟩,⟨⟨(R u79 Z739 79),(R Z5178 u86 86),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u68 Z1860 68),Z6589,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2742 117),Z3738⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4186 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5723,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2225,Z7070,Z2225,Z2225⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u79 Z316 79),(R Z4567 u106 106),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1364,Z5970,Z1364,Z1364⟩,⟨Z2415,(R Z7473 u64 64),Z2415,Z2415⟩,Z3258⟩,⟨⟨(R u68 Z577 68),Z4732,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z6306,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2610,(R Z7795 u64 64),Z2610,Z2610⟩,Z3501⟩,⟨⟨(R u79 Z756 79),Z5368,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u102 Z1967 102),(R Z6650 u64 64),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u53 Z2762 53),Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4312,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1178 87),(R Z5768 u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2249,(R (R Z7162 u64 64) u104 104),Z2249,Z2249⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z361 68),Z4613,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1395 32),Z6066,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u79 Z2443 79),Z7567,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3323⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z5101 u86 86),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u102 Z1750 102),Z6382,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2667,(R (R Z7841 u64 64) u104 104),Z2667,Z2667⟩,Z3633⟩,⟨⟨(R u65 Z851 65),Z5426,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2002,Z6702,Z2002,Z2002⟩,(R u117 Z2835 117),Z3868⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4392,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1274 121),Z5806,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2319,(R Z7264 u64 64),Z2319,Z2319⟩,(R u124 Z3098 124)⟩,⟨⟨(R u65 Z428 65),Z4648,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1499,Z6142,Z1499,Z1499⟩,⟨(R Z2475 u64 64),Z7641,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3380⟩,⟨⟨(R u78 Z691 78),(R (R Z5149 u86 86) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1816,(R Z6470 u104 104),Z1816,Z1816⟩,(R u124 Z2710 124),Z3707⟩,⟨⟨Z941,Z5536,Z941,Z941⟩,⟨Z2055,(R Z6855 u64 64),Z2055,Z2055⟩,(R Z2906 u104 104),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4166 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),Z5579,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2189,(R Z7023 u104 104),Z2189,Z2189⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4536,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R Z1337 u94 94),Z5852,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u102 (R u78 Z2389 78) 102),(R Z7433 u64 64),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,(R Z3207 u94 94)⟩,⟨⟨Z543,Z4696,Z543,Z543⟩,⟨(R u79 Z1595 79),Z6234,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7727,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3446⟩,⟨⟨(R u79 Z743 79),(R Z5183 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6606 u104 104),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R u117 Z2747 117),Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4274 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u30 Z1087 30),Z5730,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2234,(R Z7081 u64 64),Z2234,Z2234⟩,(R u121 Z2979 121)⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z4576 u106 106),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1375,Z5998,Z1375,Z1375⟩,⟨Z2429,(R Z7482 u64 64),Z2429,Z2429⟩,Z3263⟩,⟨⟨(R u68 Z587 68),(R Z5086 u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1659,(R Z6326 u104 104),Z1659,Z1659⟩,⟨Z2634,(R Z7819 u104 104),Z2634,Z2634⟩,Z3568⟩,⟨⟨(R u32 Z778 32),Z5386,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6662 u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R u117 Z2784 117),Z3806⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4340,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1182,(R Z5778 u106 106),Z1182,Z1182⟩,⟨(R Z2268 u60 60),Z7191,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u68 Z372 68),Z4620,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u124 Z1429 124),Z6082,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2448,Z7586,Z2448,Z2448⟩,Z3341⟩,⟨⟨(R u79 Z637 79),(R Z5107 u86 86),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1787,Z6402,Z1787,Z1787⟩,⟨Z2689,(R Z7850 u64 64),Z2689,Z2689⟩,Z3642⟩,⟨⟨Z889,Z5462,Z889,Z889⟩,⟨(R Z2024 u104 104),Z6716,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u117 (R u87 Z2845 87) 117),Z3876⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4402,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1280 121),Z5817,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2342,Z7287,Z2342,Z2342⟩,(R u124 Z3102 124)⟩,⟨⟨Z440,Z4666,Z440,Z440⟩,⟨(R u30 Z1507 30),Z6158,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2486,Z7658,Z2486,Z2486⟩,Z3386⟩,⟨⟨(R u78 Z700 78),(R (R Z5155 u86 86) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u4 Z1825 4),(R Z6489 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2725 53),Z3718⟩,⟨⟨(R u87 Z954 87),(R Z5544 u106 106),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u57 Z2089 57),Z6914,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z2911 u104 104),(R Z4130 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4173 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),Z5586,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2210,(R Z7030 u64 64),Z2210,Z2210⟩,(R u121 Z2945 121)⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z4546,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1341,Z5858,Z1341,Z1341⟩,⟨Z2402,Z7442,Z2402,Z2402⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z555 4),Z4713,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z6266,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2581,(R Z7781 u64 64),Z2581,Z2581⟩,Z3472⟩,⟨⟨(R u79 Z747 79),(R Z5189 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u117 Z1909 117),Z6622,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2751 117),Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4290,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1160 87),Z5741,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2238,Z7109,Z2238,Z2238⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z340 4),(R Z4585 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1387,Z6022,Z1387,Z1387⟩,⟨Z2433,Z7508,Z2433,Z2433⟩,(R u124 Z3296 124)⟩,⟨⟨Z599,(R (R Z5092 u86 86) u106 106),Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z6346 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z7827,Z2658,Z2658⟩,Z3585⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z5406,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u102 Z1975 102),Z6674,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u53 Z2807 53),Z3829⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4361,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1235,(R Z5785 u106 106),Z1235,Z1235⟩,⟨(R u124 Z2278 124),(R Z7221 u104 104),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u1 Z392 1),Z4628,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1441 u96 96),(R Z6098 u64 64),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2458,Z7615,Z2458,Z2458⟩,Z3355⟩,⟨⟨(R u79 Z641 79),(R Z5111 u86 86),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1796,(R Z6426 u104 104),Z1796,Z1796⟩,(R u124 Z2694 124),Z3683⟩,⟨⟨(R Z911 u86 86),Z5479,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z2028 u104 104),Z6781,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z2859,Z3881⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4414,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u30 Z1300 30),Z5822,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2347,(R Z7342 u64 64),Z2347,Z2347⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z472 78),Z4672,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z6174,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2496,(R (R Z7677 u64 64) u104 104),Z2496,Z2496⟩,Z3415⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5165 u86 86),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u4 Z1834 4),Z6498,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2731 53),Z3725⟩,⟨⟨Z970,Z5552,Z970,Z970⟩,⟨(R u121 Z2125 121),(R Z6940 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2929 57),(R Z4136 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4181 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R Z5715 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2217,(R Z7035 u64 64),Z2217,Z2217⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z303 u15 15),(R Z4556 u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1349,Z5868,Z1349,Z1349⟩,⟨Z2407,Z7459,Z2407,Z2407⟩,Z3237⟩,⟨⟨(R u4 Z563 4),Z4720,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1611 32),(R Z6290 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2585,Z7788,Z2585,Z2585⟩,Z3493⟩,⟨⟨(R u79 Z751 79),Z5335,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u117 Z1917 117),Z6634,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2755 53),Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4305,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1164 87),(R Z5757 u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2242,(R Z7144 u64 64),Z2242,Z2242⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u4 Z347 4),Z4592,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1391,Z6038,Z1391,Z1391⟩,⟨(R u79 Z2437 79),(R Z7533 u104 104),(R u79 Z2437 79),(R u79 Z2437 79)⟩,(R u124 Z3307 124)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5096 u86 86),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1734 u38 38),Z6358,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2662,(R (R Z7836 u64 64) u104 104),Z2662,Z2662⟩,Z3613⟩,⟨⟨(R u1 Z814 1),Z5413,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1984,(R Z6688 u64 64),Z1984,Z1984⟩,(R u53 Z2818 53),Z3839⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4380,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1265 121),Z5795,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2295,(R Z7242 u104 104),Z2295,Z2295⟩,(R u124 Z3094 124)⟩,⟨⟨(R u65 Z421 65),Z4641,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1495 u94 94),Z6114,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2465,Z7634,Z2465,Z2465⟩,Z3373⟩,⟨⟨(R u78 Z683 78),(R Z5142 u86 86),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1808,(R Z6448 u64 64),Z1808,Z1808⟩,(R u124 Z2703 124),Z3690⟩,⟨⟨(R Z916 u86 86),Z5504,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2040,(R Z6805 u64 64),Z2040,Z2040⟩,(R Z2883 u64 64),Z3885⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4516 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1316,Z5838,Z1316,Z1316⟩,⟨Z2354,(R Z7385 u104 104),Z2354,Z2354⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z514 u15 15),Z4678,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1557 32),Z6190,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2504 u104 104),(R Z7687 u64 64),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3424⟩,⟨⟨(R u79 Z735 79),(R Z5172 u86 86),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u68 Z1848 68),(R Z6530 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2738 117),Z3732⟩,⟨⟨(R u4 Z980 4),Z5559,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2147,(R Z6970 u64 64),Z2147,Z2147⟩,(R u121 Z2933 121),(R (R Z4150 u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4160 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),Z5572,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2157,(R Z7015 u64 64),Z2157,Z2157⟩,(R u121 Z2938 121)⟩,⟨⟨Z225,Z4526,Z225,Z225⟩,⟨Z1330,Z5846,Z1330,Z1330⟩,⟨(R u102 Z2382 102),(R Z7428 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u79 Z531 79),Z4689,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1592,Z6218,Z1592,Z1592⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7715,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3441⟩,⟨⟨(R u79 Z740 79),(R Z5179 u86 86),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u68 Z1864 68),Z6594,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2743 117),Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4188 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5724,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2228,Z7071,Z2228,Z2228⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u87 Z317 87),(R Z4568 u106 106),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1369,Z5974,Z1369,Z1369⟩,⟨Z2418,(R Z7474 u104 104),Z2418,Z2418⟩,Z3259⟩,⟨⟨(R u68 Z580 68),(R Z5074 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z6314,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2611,Z7801,Z2611,Z2611⟩,Z3505⟩,⟨⟨(R u79 Z757 79),Z5369,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1968 102),(R Z6652 u64 64),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u117 Z2780 117),Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4316,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1179 87),(R Z5769 u106 106),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2264,(R Z7171 u64 64),Z2264,Z2264⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z365 68),Z4614,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1418 u60 60),Z6070,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u79 Z2445 79),Z7576,(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3331⟩,⟨⟨(R u78 Z631 78),(R Z5104 u86 86),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1762 u106 106),Z6386,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2672,(R (R Z7842 u64 64) u104 104),Z2672,Z2672⟩,Z3637⟩,⟨⟨(R u65 Z854 65),Z5427,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2003,(R Z6706 u64 64),Z2003,Z2003⟩,(R u117 (R u87 Z2836 87) 117),Z3873⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4396,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1276 121),Z5809,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2320,Z7274,Z2320,Z2320⟩,(R u124 Z3099 124)⟩,⟨⟨(R u65 Z430 65),Z4656,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z6146 u104 104),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R Z2477 u64 64),(R Z7642 u64 64),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3382⟩,⟨⟨(R u78 Z693 78),(R (R Z5150 u86 86) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1817,Z6474,Z1817,Z1817⟩,Z2715,Z3710⟩,⟨⟨(R Z942 u23 23),Z5537,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z2056 u38 38),(R (R Z6873 u64 64) u104 104),(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R Z2908 u104 104),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4169 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),Z5580,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2196,(R Z7024 u104 104),Z2196,Z2196⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z4538,(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨Z1338,Z5853,Z1338,Z1338⟩,⟨(R u78 Z2390 78),Z7435,(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u4 Z548 4),Z4701,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z6238,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7770 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3469⟩,⟨⟨(R u79 Z744 79),(R Z5185 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6610,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u117 Z2748 117),Z3757⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4275 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,Z5731,Z1088,Z1088⟩,⟨Z2235,Z7087,Z2235,Z2235⟩,(R u121 Z2981 121)⟩,⟨⟨Z334,(R Z4581 u106 106),Z334,Z334⟩,⟨Z1381,Z6002,Z1381,Z1381⟩,⟨Z2430,(R Z7485 u64 64),Z2430,Z2430⟩,(R u124 Z3291 124)⟩,⟨⟨(R u68 Z589 68),(R Z5087 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u1 Z1663 1),Z6330,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z7820 u104 104),Z2635,Z2635⟩,Z3574⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5388,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6666 u104 104),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R u117 (R u102 Z2785 102) 117),Z3823⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4344,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 Z1197 32),(R Z5781 u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2273,Z7200,Z2273,Z2273⟩,(R u121 Z3041 121)⟩,⟨⟨(R u68 Z377 68),Z4622,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u124 Z1430 124),Z6086,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2454,(R Z7599 u104 104),Z2454,Z2454⟩,Z3351⟩,⟨⟨(R u79 Z638 79),(R Z5108 u86 86),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1788,Z6406,Z1788,Z1788⟩,⟨(R Z2691 u60 60),(R Z7851 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3645⟩,⟨⟨Z890,(R Z5465 u106 106),Z890,Z890⟩,⟨(R Z2025 u104 104),(R Z6725 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u117 Z2846 117),Z3877⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4404,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1282,Z5818,Z1282,Z1282⟩,⟨Z2344,(R Z7291 u64 64),Z2344,Z2344⟩,(R u124 Z3103 124)⟩,⟨⟨(R Z461 u14 14),Z4668,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u30 Z1509 30),Z6162,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2487,(R Z7659 u64 64),Z2487,Z2487⟩,Z3390⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5156 u86 86) u106 106),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u4 Z1827 4),(R Z6490 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2726 53),Z3719⟩,⟨⟨(R u87 Z956 87),(R Z5546 u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u57 Z2095 57),(R Z6916 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2914 57),(R Z4132 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4174 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R Z5709 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2212,Z7031,Z2212,Z2212⟩,Z2946⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z4548,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1343,Z5859,Z1343,Z1343⟩,⟨Z2403,(R Z7443 u64 64),Z2403,Z2403⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z557 4),Z4714,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z6270 u104 104),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2582,(R Z7783 u104 104),Z2582,Z2582⟩,Z3488⟩,⟨⟨(R u79 Z748 79),(R Z5192 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u117 Z1911 117),(R Z6626 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2752 117),Z3775⟩⟩,⟨⟨⟨Z88,Z4291,Z88,Z88⟩,⟨(R u87 Z1161 87),Z5742,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2239,(R Z7117 u64 64),Z2239,Z2239⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z341 4),(R Z4586 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1388,(R Z6026 u64 64),Z1388,Z1388⟩,⟨(R u79 Z2434 79),Z7510,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3298⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5093 u86 86),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u65 Z1698 65),(R Z6348 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z7830,Z2659,Z2659⟩,Z3591⟩,⟨⟨(R u79 Z791 79),Z5407,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6678,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R u53 Z2808 53),Z3830⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4362,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 Z1239 57),(R Z5788 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u124 Z2285 124),Z7227,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u1 Z398 1),Z4632,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z6100 u64 64),Z1447,Z1447⟩,⟨Z2459,(R Z7620 u104 104),Z2459,Z2459⟩,Z3357⟩,⟨⟨(R u78 Z679 78),(R Z5113 u86 86),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1802,Z6430,Z1802,Z1802⟩,(R u124 Z2697 124),Z3684⟩,⟨⟨(R Z913 u86 86),Z5492,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2029,Z6782,Z2029,Z2029⟩,Z2878,Z3882⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4416,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1302,Z5823,Z1302,Z1302⟩,⟨Z2348,Z7367,Z2348,Z2348⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z478 78),Z4673,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u30 Z1518 30),Z6178,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2499,(R Z7681 u64 64),Z2499,Z2499⟩,Z3417⟩,⟨⟨(R u79 Z732 79),(R Z5166 u86 86),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u4 Z1836 4),Z6502,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2735 53),Z3726⟩,⟨⟨(R u4 Z973 4),Z5554,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2126 121),(R Z6945 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2930 121),(R Z4145 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4182 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5717,Z1023,Z1023⟩,⟨Z2219,(R Z7036 u64 64),Z2219,Z2219⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z4560 u106 106),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1355,Z5871,Z1355,Z1355⟩,⟨Z2409,(R Z7460 u64 64),Z2409,Z2409⟩,Z3243⟩,⟨⟨(R u4 Z564 4),Z4729,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1612 32),Z6294,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2602,(R Z7790 u64 64),Z2602,Z2602⟩,Z3495⟩,⟨⟨(R u79 Z752 79),Z5338,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1955 102),Z6638,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u53 Z2757 53),Z3782⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4306,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1167 87),(R Z5763 u106 106),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2243,(R Z7151 u64 64),Z2243,Z2243⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u4 Z351 4),Z4596,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1392,Z6042,Z1392,Z1392⟩,⟨Z2439,(R Z7538 u64 64),Z2439,Z2439⟩,(R Z3314 u96 96)⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5097 u86 86),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R Z1735 u38 38),Z6370,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2663,(R Z7837 u104 104),Z2663,Z2663⟩,Z3619⟩,⟨⟨(R u1 Z825 1),Z5414,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1986,Z6694,Z1986,Z1986⟩,(R u53 Z2820 53),Z3854⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4382 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1268 121),Z5797,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2299,Z7246,Z2299,Z2299⟩,(R u124 Z3095 124)⟩,⟨⟨(R u65 Z422 65),Z4642,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1496 u94 94),Z6126,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2467,Z7636,Z2467,Z2467⟩,Z3375⟩,⟨⟨(R u78 Z685 78),(R Z5143 u86 86),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1813,Z6450,Z1813,Z1813⟩,(R u124 Z2706 124),Z3691⟩,⟨⟨Z917,Z5508,Z917,Z917⟩,⟨Z2050,(R Z6823 u104 104),Z2050,Z2050⟩,(R Z2884 u64 64),Z3886⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4518,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1317,Z5839,Z1317,Z1317⟩,⟨Z2360,Z7399,Z2360,Z2360⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z515 u15 15),Z4680,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1560 32),Z6202,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2505 u104 104),(R Z7699 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3425⟩,⟨⟨(R u79 Z736 79),(R Z5174 u86 86),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u68 Z1853 68),(R Z6532 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2739 117),Z3733⟩,⟨⟨(R u4 Z982 4),Z5561,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2148,(R Z6981 u64 64),Z2148,Z2148⟩,(R u121 Z2934 121),(R (R Z4152 u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4162 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z990 4),Z5575,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2160,Z7018,Z2160,Z2160⟩,(R u121 Z2939 121)⟩,⟨⟨Z228,Z4528,Z228,Z228⟩,⟨(R Z1335 u94 94),Z5848,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u102 (R u78 Z2383 78) 102),Z7431,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,Z3205⟩,⟨⟨(R u79 Z532 79),Z4690,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z6226,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7720 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3443⟩,⟨⟨(R u79 Z741 79),(R Z5181 u86 86),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1871,(R Z6600 u64 64),Z1871,Z1871⟩,(R u117 Z2744 117),Z3749⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4256,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z5725,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2230,(R Z7076 u104 104),Z2230,Z2230⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R Z4572 u106 106),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨Z1372,Z5982,Z1372,Z1372⟩,⟨(R Z2423 u15 15),(R Z7476 u104 104),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3260⟩,⟨⟨(R u68 Z581 68),(R Z5077 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1623 32),Z6318,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2613,(R (R Z7807 u64 64) u104 104),Z2613,Z2613⟩,Z3563⟩,⟨⟨Z758,Z5371,Z758,Z758⟩,⟨(R u102 Z1969 102),(R Z6654 u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u117 Z2781 117),Z3797⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4328,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u87 Z1180 87),(R Z5770 u106 106),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2266 u60 60),(R Z7172 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u68 Z366 68),Z4616,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1423,Z6074,Z1423,Z1423⟩,⟨(R u79 Z2446 79),(R Z7577 u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3337⟩,⟨⟨(R u78 Z633 78),(R (R Z5105 u86 86) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1765,Z6394,Z1765,Z1765⟩,⟨Z2673,(R Z7845 u64 64),Z2673,Z2673⟩,Z3639⟩,⟨⟨Z882,Z5429,Z882,Z882⟩,⟨Z2016,(R Z6708 u64 64),Z2016,Z2016⟩,(R u117 Z2843 117),Z3874⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4397,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1277 121),Z5812,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2321,Z7275,Z2321,Z2321⟩,(R u124 Z3100 124)⟩,⟨⟨(R u65 Z431 65),Z4658,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z6150,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2481,Z7653,Z2481,Z2481⟩,Z3384⟩,⟨⟨(R u78 Z696 78),(R (R Z5151 u86 86) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1818,Z6478,Z1818,Z1818⟩,(R u53 Z2721 53),Z3712⟩,⟨⟨(R u87 Z948 87),Z5538,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2083,Z6898,Z2083,Z2083⟩,(R Z2909 u104 104),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4170 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),Z5582,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2198,(R (R Z7026 u64 64) u104 104),Z2198,Z2198⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4540,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R Z1339 u94 94),Z5855,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u102 (R u78 Z2394 78) 102),(R Z7438 u104 104),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u4 Z551 4),Z4704,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u87 Z1597 87),Z6246,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2560,(R Z7776 u104 104),Z2560,Z2560⟩,Z3470⟩,⟨⟨(R u79 Z745 79),(R Z5186 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6614,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u117 Z2749 117),Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4284,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u30 Z1090 30),Z5736,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2236,Z7090,Z2236,Z2236⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z335 4),(R Z4582 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1384,(R Z6006 u104 104),Z1384,Z1384⟩,⟨(R u79 Z2431 79),(R Z7487 u64 64),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3292⟩,⟨⟨(R u68 Z590 68),(R Z5088 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1680,Z6334,Z1680,Z1680⟩,⟨Z2639,(R (R Z7822 u64 64) u104 104),Z2639,Z2639⟩,Z3575⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5399,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6670 u64 64) u104 104),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R u117 (R u102 Z2787 102) 117),Z3826⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4352,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1218 87),(R Z5782 u106 106),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u124 Z2274 124),(R Z7201 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3084 124)⟩,⟨⟨Z387,Z4624,Z387,Z387⟩,⟨(R u124 Z1435 124),Z6090,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2455,Z7602,Z2455,Z2455⟩,Z3352⟩,⟨⟨(R u79 Z639 79),(R Z5109 u86 86),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1790,Z6418,Z1790,Z1790⟩,⟨(R Z2692 u60 60),(R Z7852 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3647⟩,⟨⟨Z899,(R Z5469 u106 106),Z899,Z899⟩,⟨(R Z2026 u104 104),(R Z6730 u64 64),(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u117 (R u87 Z2847 87) 117),Z3878⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4408,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1288,Z5819,Z1288,Z1288⟩,⟨Z2345,Z7295,Z2345,Z2345⟩,(R u124 Z3104 124)⟩,⟨⟨(R Z462 u14 14),Z4669,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z6166 u64 64),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2490,(R Z7666 u64 64),Z2490,Z2490⟩,Z3412⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5163 u86 86),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u4 Z1828 4),(R Z6491 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2728 53),Z3721⟩,⟨⟨(R u87 Z961 87),(R Z5549 u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u121 Z2121 121),(R Z6931 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2917 57),(R Z4133 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4175 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R Z5712 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2215,(R Z7033 u64 64),Z2215,Z2215⟩,(R u57 Z2951 57)⟩,⟨⟨Z281,Z4552,Z281,Z281⟩,⟨Z1346,Z5862,Z1346,Z1346⟩,⟨Z2404,(R Z7455 u104 104),Z2404,Z2404⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z560 4),Z4716,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z6274,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2583,(R Z7785 u104 104),Z2583,Z2583⟩,Z3489⟩,⟨⟨(R u79 Z749 79),Z5329,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u117 Z1913 117),(R Z6628 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2753,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4292,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1162 87),Z5745,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2240,Z7119,Z2240,Z2240⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z345 4),(R Z4588 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1389,(R Z6028 u64 64),Z1389,Z1389⟩,⟨Z2435,(R Z7511 u64 64),Z2435,Z2435⟩,(R u124 Z3301 124)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5094 u86 86),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u65 Z1700 65),Z6350,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,(R Z7831 u64 64),Z2660,Z2660⟩,Z3595⟩,⟨⟨(R u79 Z793 79),Z5408,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1977,Z6682,Z1977,Z1977⟩,(R u53 Z2809 53),Z3835⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4364,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1242 57),Z5789,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2287 124),Z7229,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u65 Z415 65),Z4634,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1450 30),Z6106,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2461,Z7627,Z2461,Z2461⟩,Z3359⟩,⟨⟨(R u78 Z680 78),(R Z5114 u86 86),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1803,Z6442,Z1803,Z1803⟩,(R u124 Z2700 124),Z3686⟩,⟨⟨Z914,Z5501,Z914,Z914⟩,⟨Z2038,(R Z6787 u104 104),Z2038,Z2038⟩,(R Z2880 u64 64),Z3883⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4418,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u30 Z1305 30),Z5830,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2349,(R Z7369 u64 64),Z2349,Z2349⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z490 u106 106),Z4675,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1553,Z6182,Z1553,Z1553⟩,⟨(R Z2501 u104 104),(R Z7684 u64 64),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3420⟩,⟨⟨(R u79 Z733 79),(R Z5167 u86 86),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1837 4),(R Z6510 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2736 53),Z3727⟩,⟨⟨(R u4 Z976 4),Z5555,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2128 121),(R Z6958 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2931 121),(R Z4148 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4184 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),Z5718,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2220,Z7038,Z2220,Z2220⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z307 u15 15) u23 23),(R Z4564 u106 106),(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨Z1358,Z5954,Z1358,Z1358⟩,⟨Z2412,(R Z7468 u104 104),Z2412,Z2412⟩,Z3245⟩,⟨⟨(R u4 Z566 4),Z4730,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1614 32),Z6298,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2607,Z7791,Z2607,Z2607⟩,Z3498⟩,⟨⟨(R u79 Z753 79),Z5339,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1957 102),Z6642,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u53 Z2758 53),Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4308,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1176 87),(R Z5764 u106 106),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2246,Z7155,Z2246,Z2246⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u4 Z352 4),Z4604,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1393,Z6046,Z1393,Z1393⟩,⟨(R u79 Z2440 79),Z7541,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3318⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z5098 u86 86),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1736,Z6374,Z1736,Z1736⟩,⟨Z2665,(R (R Z7839 u64 64) u104 104),Z2665,Z2665⟩,Z3620⟩,⟨⟨(R u65 Z840 65),Z5417,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1995,(R Z6698 u64 64),Z1995,Z1995⟩,(R u117 Z2833 117),Z3861⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4384 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1270 121),Z5800,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2316,(R Z7259 u104 104),Z2316,Z2316⟩,(R u124 Z3096 124)⟩,⟨⟨(R u65 Z424 65),Z4644,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1497 u94 94),Z6134,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2469,(R Z7637 u104 104),Z2469,Z2469⟩,Z3376⟩,⟨⟨(R u78 Z687 78),(R Z5146 u86 86),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1814,Z6462,Z1814,Z1814⟩,(R u124 Z2707 124),Z3692⟩,⟨⟨(R Z938 u23 23),Z5534,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z2052 u38 38),(R Z6828 u64 64),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R Z2885 u64 64),(R Z3902 u86 86)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4520,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1322,Z5841,Z1322,Z1322⟩,⟨(R Z2371 u14 14),Z7423,(R Z2371 u14 14),(R Z2371 u14 14)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z517,Z4685,Z517,Z517⟩,⟨Z1566,Z6206,Z1566,Z1566⟩,⟨(R Z2506 u104 104),Z7702,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3427⟩,⟨⟨(R u79 Z737 79),(R Z5176 u86 86),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u68 Z1854 68),Z6570,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2740 117),Z3735⟩,⟨⟨(R u4 Z984 4),Z5564,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2149,(R Z6991 u64 64),Z2149,Z2149⟩,(R u121 Z2935 121),(R Z4156 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4164 u86 86),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z999 68),Z5577,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2161,(R Z7021 u64 64),Z2161,Z2161⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z249 u14 14),Z4529,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1336 u94 94),Z5849,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u78 Z2384 78),Z7432,(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u79 Z538 79),Z4692,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u87 Z1594 87),(R Z6232 u64 64),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7721 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3445⟩,⟨⟨(R u79 Z742 79),(R Z5182 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u53 Z1885 53),Z6602,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2745 117),Z3753⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4272,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),Z5726,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2233,Z7080,Z2233,Z2233⟩,(R u121 Z2977 121)⟩,⟨⟨(R u79 Z322 79),(R Z4573 u106 106),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1373,Z5986,Z1373,Z1373⟩,⟨Z2428,(R (R Z7478 u64 64) u104 104),Z2428,Z2428⟩,Z3261⟩,⟨⟨(R u68 Z586 68),(R Z5082 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6322,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2623,(R Z7817 u64 64),Z2623,Z2623⟩,Z3566⟩,⟨⟨(R u32 Z777 32),(R Z5381 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u102 Z1970 102),(R Z6658 u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u117 (R u102 Z2782 102) 117),Z3799⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4336,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u87 Z1181 87),(R Z5772 u106 106),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2267 u60 60),Z7190,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z371 68),Z4618,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u124 Z1424 124),(R Z6078 u104 104),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u79 Z2447 79),(R Z7582 u104 104),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3339⟩,⟨⟨(R u78 Z635 78),(R Z5106 u86 86),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1782,(R Z6398 u64 64),Z1782,Z1782⟩,⟨Z2679,(R Z7847 u64 64),Z2679,Z2679⟩,Z3641⟩,⟨⟨Z885,Z5460,Z885,Z885⟩,⟨Z2021,(R Z6710 u64 64),Z2021,Z2021⟩,(R u117 Z2844 117),Z3875⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4400,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1279 121),Z5816,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,(R Z7280 u104 104),Z2334,Z2334⟩,(R u124 Z3101 124)⟩,⟨⟨Z436,Z4660,Z436,Z436⟩,⟨(R u32 (R u30 Z1504 30) 32),Z6154,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2483,(R Z7654 u104 104),Z2483,Z2483⟩,Z3385⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5152 u86 86) u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u4 Z1822 4),Z6486,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2724 53),Z3713⟩,⟨⟨(R u87 Z950 87),Z5540,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u57 Z2086 57),(R Z6900 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2910 u104 104),(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4172 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),Z5583,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2207,Z7028,Z2207,Z2207⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z256 78),Z4545,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1340 u94 94),Z5856,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2401,Z7441,Z2401,Z2401⟩,Z3211⟩,⟨⟨(R u4 Z554 4),Z4708,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u79 Z1598 79),Z6262,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2576,Z7778,Z2576,Z2576⟩,Z3471⟩,⟨⟨(R u79 Z746 79),(R Z5188 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6618,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,(R u117 Z2750 117),Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4288,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u30 Z1093 30),Z5737,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2237,Z7107,Z2237,Z2237⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z339 4),(R Z4584 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1386,Z6010,Z1386,Z1386⟩,⟨Z2432,Z7501,Z2432,Z2432⟩,(R u124 Z3295 124)⟩,⟨⟨(R u68 Z592 68),(R Z5091 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),Z6342,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z7824,Z2649,Z2649⟩,Z3581⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z5402,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6672 u64 64) u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z2806,Z3827⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4356,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5784 u106 106),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u124 Z2276 124),Z7220,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u1 Z389 1),Z4626,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u124 Z1436 124),Z6094,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2456,(R Z7604 u64 64),Z2456,Z2456⟩,Z3353⟩,⟨⟨(R u79 Z640 79),(R Z5110 u86 86),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1794,Z6422,Z1794,Z1794⟩,Z2693,Z3651⟩,⟨⟨Z905,Z5477,Z905,Z905⟩,⟨(R Z2027 u104 104),Z6767,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u117 (R u87 Z2848 87) 117),Z3880⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4413,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u30 Z1299 30),Z5821,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2346,Z7308,Z2346,Z2346⟩,Z3105⟩,⟨⟨Z464,Z4670,Z464,Z464⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z6168 u64 64),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2492,(R Z7672 u64 64),Z2492,Z2492⟩,Z3413⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5164 u86 86),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u4 Z1831 4),(R Z6492 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2729 53),Z3722⟩,⟨⟨Z967,Z5551,Z967,Z967⟩,⟨(R u121 Z2123 121),Z6934,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2921 57),(R Z4134 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4176 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R Z5713 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2216,Z7034,Z2216,Z2216⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4553 u106 106),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1347,Z5864,Z1347,Z1347⟩,⟨Z2406,Z7458,Z2406,Z2406⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z561 4),Z4718,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z6286,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2584,(R (R Z7786 u64 64) u104 104),Z2584,Z2584⟩,Z3491⟩,⟨⟨(R u79 Z750 79),Z5334,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u117 Z1914 117),(R Z6630 u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2754 53),Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4296,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1163 87),Z5748,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2241,Z7126,Z2241,Z2241⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z346 4),Z4590,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1390,Z6030,Z1390,Z1390⟩,⟨(R u79 Z2436 79),Z7520,(R u79 Z2436 79),(R u79 Z2436 79)⟩,(R u124 Z3302 124)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5095 u86 86),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1712,Z6354,Z1712,Z1712⟩,⟨Z2661,(R Z7834 u104 104),Z2661,Z2661⟩,Z3596⟩,⟨⟨Z811,Z5410,Z811,Z811⟩,⟨Z1982,(R Z6686 u64 64),Z1982,Z1982⟩,(R u53 Z2817 53),Z3837⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4368,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1248 57),Z5794,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2290 u106 106),(R Z7237 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u65 Z418 65),Z4636,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1473,Z6110,Z1473,Z1473⟩,⟨Z2463,(R Z7631 u64 64),Z2463,Z2463⟩,Z3372⟩,⟨⟨(R u78 Z682 78),(R Z5140 u86 86),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1805,(R Z6446 u64 64),Z1805,Z1805⟩,(R u124 Z2701 124),Z3689⟩,⟨⟨(R Z915 u86 86),Z5502,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2039,(R Z6792 u64 64),Z2039,Z2039⟩,(R Z2881 u64 64),Z3884⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4420,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1312,Z5833,Z1312,Z1312⟩,⟨Z2351,Z7379,Z2351,Z2351⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z493,Z4677,Z493,Z493⟩,⟨(R u32 Z1554 32),Z6186,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2502 u104 104),(R Z7686 u64 64),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3422⟩,⟨⟨(R u79 Z734 79),(R Z5170 u86 86),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u4 Z1838 4),Z6526,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2737 117),Z3729⟩,⟨⟨(R u4 Z978 4),Z5557,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2131 u106 106),Z6968,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2932 121),(R (R Z4149 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4185 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5721,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2224,Z7042,Z2224,Z2224⟩,(R u57 Z2956 57)⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R Z4565 u106 106),(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨Z1363,Z5958,Z1363,Z1363⟩,⟨Z2413,Z7469,Z2413,Z2413⟩,Z3247⟩,⟨⟨(R u68 Z574 68),Z4731,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z6302,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2608,(R Z7793 u64 64),Z2608,Z2608⟩,Z3500⟩,⟨⟨(R u79 Z755 79),Z5365,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1959 102),Z6646,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u53 Z2760 53),Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4310,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1177 87),(R Z5767 u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2247,(R Z7160 u104 104),Z2247,Z2247⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u4 Z353 4),Z4608,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1394,Z6054,Z1394,Z1394⟩,⟨(R u79 Z2442 79),Z7557,(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3319⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5100 u86 86),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u102 Z1744 102),(R Z6378 u104 104),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2666,(R Z7840 u104 104),Z2666,Z2666⟩,Z3627⟩,⟨⟨(R u65 Z845 65),Z5425,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1998,(R Z6700 u64 64),Z1998,Z1998⟩,(R u117 Z2834 117),Z3866⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4388,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1271 121),Z5801,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2318,Z7262,Z2318,Z2318⟩,(R u124 Z3097 124)⟩,⟨⟨(R u65 Z427 65),Z4646,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1498 u94 94),Z6138,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2472,Z7640,Z2472,Z2472⟩,Z3378⟩,⟨⟨(R u78 Z689 78),(R Z5147 u86 86),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1815,Z6466,Z1815,Z1815⟩,(R u124 Z2709 124),Z3696⟩,⟨⟨(R Z940 u23 23),Z5535,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z2053 u38 38),Z6830,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z2903,Z3910⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4522,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1328,Z5842,Z1328,Z1328⟩,⟨(R u102 Z2376 102),Z7425,(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z518 u15 15),Z4686,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u87 Z1590 87),(R Z6210 u104 104),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7703,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3428⟩,⟨⟨(R u79 Z738 79),(R Z5177 u86 86),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u68 Z1859 68),(R Z6578 u104 104),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2741 117),Z3737⟩,⟨⟨(R u4 Z986 4),Z5567,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2151,Z7005,Z2151,Z2151⟩,(R u121 Z2936 121),(R Z4157 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22762 ok22762)
