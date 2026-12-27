import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s25095 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026907583170199580) (lf 155653) (lf 155653)) (node (lf 3154485291) (lf 8265069185507607035956) (lf 3154485291) (lf 3154485291)) (node (lf 1108007568553951430) (lf 15235530972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178785) (lf 122056125956122) (lf 3178785) (lf 3178785))) (node (node (lf 1155085) (lf 1008923970718318620) (lf 1155085) (lf 1155085)) (node (lf 11584834534455804051482) (lf 7896134317226884448332) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 128108474179749) (lf 846753701665669132) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490139) (lf 120957285629988) (lf 3490139) (lf 3490139))) (node (node (lf 1677910037) (lf 9371873817837565493278) (lf 1677910037) (lf 1677910037)) (node (lf 56630687948871) (lf 1022399588314824718) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449731119) (lf 122055320862734) (lf 7449731119) (lf 7449731119)) (node (lf 86870344450078) (lf 120959433113668) (lf 86870344450078) (lf 86870344450078))) (node (node (lf 122606352326799) (lf 1135032458745249836) (lf 122606352326799) (lf 122606352326799)) (node (lf 8707854109071898132676) (lf 124809469231136) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114783959) (lf 999883789738131478) (lf 17114783959) (lf 17114783959)) (lf 112159246352438))) (node (node (node (lf 1335435) (lf 3624255516) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852390) (lf 1135009369000722486) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16980353229) (lf 666609714825691148) (lf 16980353229) (lf 16980353229)) (node (lf 3457327) (lf 747685503234785312) (lf 3457327) (lf 3457327))) (node (node (lf 86871016292486) (lf 918821190502809630) (lf 86871016292486) (lf 86871016292486)) (node (lf 33539064438813) (lf 9372081008709192351820) (lf 33539064438813) (lf 33539064438813)) (node (lf 57731273498665) (lf 1044956069225103372) (lf 57731273498665) (lf 57731273498665)) (node (lf 3285391) (lf 120957419847718) (lf 3285391) (lf 3285391))) (node (node (lf 828750302635278484) (lf 102258474074156) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1646665) (lf 1022408384810631188) (lf 1646665) (lf 1646665)) (node (lf 974947) (lf 693635712381304852) (lf 974947) (lf 974947)) (lf 8925855788)) (node (node (lf 53328528777233) (lf 138546787041326) (lf 53328528777233) (lf 53328528777233)) (node (lf 122609439662223) (lf 1022431475763118118) (lf 122609439662223) (lf 122609439662223)) (node (lf 1139548161054703804) (lf 7674593214670058078230) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 1135009369605242938))) (node (node (node (lf 319495) (lf 1026919677798285340) (lf 319495) (lf 319495)) (node (lf 33538930286613) (lf 1144037459110920246) (lf 33538930286613) (lf 33538930286613)) (node (lf 9371954918370892693662) (lf 693631312589963276) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3350935) (lf 990895282852429856) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 1134993975837835294) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705583) (lf 9371972927815693402198) (lf 69823216705583) (lf 69823216705583)) (node (lf 1941731) (lf 5903651735997144842254) (lf 1941731) (lf 1941731)) (node (lf 3473789) (lf 882808885621538876) (lf 3473789) (lf 3473789))) (node (node (lf 102264984453258) (lf 117653515976748) (lf 102264984453258) (lf 102264984453258)) (node (lf 15638077641) (lf 124804636803094) (lf 15638077641) (lf 15638077641)) (node (lf 2056419) (lf 747678906165018644) (lf 2056419) (lf 2056419)) (lf 139647037456428)) (node (node (lf 12013854883) (lf 1008923970718318638) (lf 12013854883) (lf 12013854883)) (node (lf 15101206729) (lf 1022431477239513148) (lf 15101206729) (lf 15101206729)) (node (lf 3195139) (lf 936831191771381782) (lf 3195139) (lf 3195139)) (lf 1035945571099918422))) (node (node (node (lf 1646745) (lf 1008908577555300380) (lf 1646745) (lf 1646745)) (node (lf 34638441930791) (lf 9298086856935755857978) (lf 34638441930791) (lf 34638441930791)) (node (lf 1859683) (lf 6936714439023520940044) (lf 1859683) (lf 1859683)) (node (lf 3490127) (lf 120957017194528) (lf 3490127) (lf 3490127))) (node (node (lf 1237015) (lf 8264979101420431556638) (lf 1237015) (lf 1237015)) (node (lf 14161600707) (lf 1022405085738827788) (lf 14161600707) (lf 14161600707)) (node (lf 7315693645) (lf 738668408375377934) (lf 7315693645) (lf 7315693645)) (node (lf 102263507337244) (lf 122060556173372) (lf 102263507337244) (lf 102263507337244))) (node (node (lf 1302559) (lf 1144026463994478636) (lf 1302559) (lf 1302559)) (node (lf 12249124497688531386436) (lf 124809469181978) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980549813) (lf 81369766543380) (lf 16980549813) (lf 16980549813)) (lf 138547525812270)) (node (node (lf 56628003282983) (lf 1144013269854765108) (lf 56628003282983) (lf 56628003282983)) (node (lf 134155184259268) (lf 124809335308356) (lf 134155184259268) (lf 134155184259268)) (node (lf 3162383) (lf 6936804518712649908250) (lf 3162383) (lf 3162383)) (lf 1135032459483644004)))) (node (node (node (node (lf 548875) (lf 3087368220) (lf 548875) (lf 548875)) (node (lf 3959808043) (lf 9298122882434240004148) (lf 3959808043) (lf 3959808043)) (node (lf 1108007568553853078) (lf 5903597691702104670220) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326241) (lf 999913476820959258) (lf 3326241) (lf 3326241))) (node (node (lf 9463480452) (lf 1026943867054456860) (lf 9463480452) (lf 9463480452)) (node (lf 103916399648923) (lf 8265105227498765598796) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003074083391570215076) (lf 936825693676224524) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375461) (lf 7231952430489609371686) (lf 3375461) (lf 3375461))) (node (node (lf 2214797333) (lf 8412724190796216795166) (lf 2214797333) (lf 2214797333)) (node (lf 98531217821735768226848774) (lf 1130491476929937422) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114718439) (lf 6124994653782087483412) (lf 17114718439) (lf 17114718439)) (node (lf 837756401035460638) (lf 120960238420048) (lf 837756401035460638) (lf 837756401035460638))) (node (node (lf 122606218043535) (lf 1144052852273938476) (lf 122606218043535) (lf 122606218043535)) (node (lf 8707854109071898083468) (lf 1022418281489170468) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852597337) (lf 6936696430122569564182) (lf 7852597337) (lf 7852597337)) (lf 123154362794038))) (node (node (node (lf 1597603) (lf 117653515911196) (lf 1597603) (lf 1597603)) (node (lf 3691421747) (lf 1008918473160097846) (lf 3691421747) (lf 3691421747)) (node (lf 123710025162911) (lf 8559955859918876213260) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473717) (lf 6936804522011184791584) (lf 3473717) (lf 3473717))) (node (node (lf 1140973581) (lf 1026907583170314270) (lf 1140973581) (lf 1140973581)) (node (lf 68723570810925) (lf 9298122896727891165262) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638241481) (lf 6936642382528994508814) (lf 15638241481) (lf 15638241481)) (node (lf 3424627) (lf 990895284463042616) (lf 3424627) (lf 3424627))) (node (node (lf 1946378259) (lf 138546786975788) (lf 1946378259) (lf 1946378259)) (node (lf 7047028807) (lf 124804502585364) (lf 7047028807) (lf 7047028807)) (node (lf 811059) (lf 6125039689778361270292) (lf 811059) (lf 811059)) (lf 9060139052)) (node (node (lf 10625756950164884652048) (lf 963872580610506798) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8781650092566125297806) (lf 1022420481854636088) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735103) (lf 828744798969462806) (lf 8523735103) (lf 8523735103)) (lf 1008918475777507404))) (node (node (node (lf 1368199) (lf 102258474139676) (lf 1368199) (lf 1368199)) (node (lf 93091568025198314593337364) (lf 1144040757645852726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287299617) (lf 8559982881516640485388) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342661) (lf 936836688792502304) (lf 3342661) (lf 3342661))) (node (node (lf 14161207443) (lf 8264952079822667284510) (lf 14161207443) (lf 14161207443)) (node (lf 69823216672799) (lf 9298185957018279116896) (lf 69823216672799) (lf 69823216672799)) (node (lf 1958115) (lf 693632413846421518) (lf 1958115) (lf 1958115)) (node (lf 3441023) (lf 120958896029756) (lf 3441023) (lf 3441023))) (node (node (lf 33537319477275) (lf 139646432886828) (lf 33537319477275) (lf 33537319477275)) (node (lf 5167996995) (lf 1022405086678351898) (lf 5167996995) (lf 5167996995)) (node (lf 1859763) (lf 828743699457835028) (lf 1859763) (lf 1859763)) (lf 102263507337262)) (node (node (lf 29140078338083) (lf 1144037459110920238) (lf 29140078338083) (lf 29140078338083)) (node (lf 1761491) (lf 124809335242812) (lf 1761491) (lf 1761491)) (node (lf 3482023) (lf 6789122479731647971354) (lf 3482023) (lf 3482023)) (lf 1135024762902249558))) (node (node (node (lf 1812045835) (lf 1144016568389681180) (lf 1812045835) (lf 1812045835)) (node (lf 93696104730989123407855654) (lf 9298122885732774887482) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 811043) (lf 6936723446222775697420) (lf 811043) (lf 811043)) (node (lf 3342673) (lf 1044956070567280672) (lf 3342673) (lf 3342673))) (node (node (lf 84023517546404981246148614) (lf 7600977379558972555294) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 55530505150531) (lf 1022420478901846028) (lf 55530505150531) (lf 55530505150531)) (node (lf 7315497005) (lf 747675609374965774) (lf 7315497005) (lf 7315497005)) (node (lf 117656804573212) (lf 114355115524158) (lf 117656804573212) (lf 117656804573212))) (node (node (lf 18144022421519) (lf 1135020364117164076) (lf 18144022421519) (lf 18144022421519)) (node (lf 121510062301387) (lf 1022408385615937568) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023543) (lf 936830092259754004) (lf 2023543) (lf 2023543)) (lf 98965106638900)) (node (node (lf 88859811120685952419553286) (lf 8264979113515059462196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1098999269451923604) (lf 124809335324742) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3195157) (lf 990893083426488346) (lf 3195157) (lf 3195157)) (lf 1135033558995271782)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286667292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 9371972909123995729972) (lf 33538124849165) (lf 33538124849165)) (node (lf 23220338762) (lf 7674485122781442850828) (lf 23220338762) (lf 23220338762)) (node (lf 3162407) (lf 122060555894810) (lf 3162407) (lf 3162407))) (node (node (lf 25840603766799) (lf 1135032458745249820) (lf 25840603766799) (lf 25840603766799)) (node (lf 1126003273486450842) (lf 8412724216084984234060) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 108203214782563297027211302) (lf 1044912086343729164) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424615) (lf 846767993571999782) (lf 3424615) (lf 3424615))) (node (node (lf 5972959257) (lf 8486529181489698734110) (lf 5972959257) (lf 5972959257)) (node (lf 118211393151171) (lf 1022424877082640398) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958097) (lf 7674521155976508391444) (lf 1958097) (lf 1958097)) (node (lf 963857190736281630) (lf 14899970136) (lf 963857190736281630) (lf 963857190736281630))) (node (node (lf 999887088878043278) (lf 1008905279020367918) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12322920481182758551566) (lf 1022425978070679588) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7047159865) (lf 720658409657204758) (lf 7047159865) (lf 7047159865)) (lf 138547525812278))) (node (node (node (lf 303109) (lf 138546786975772) (lf 303109) (lf 303109)) (node (lf 12550840499) (lf 1008919572671742006) (lf 12550840499) (lf 12550840499)) (node (lf 140202699579599) (lf 675616915825278988) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309881) (lf 990893083829141536) (lf 3309881) (lf 3309881))) (node (node (lf 5435957261) (lf 86865042849822) (lf 5435957261) (lf 5435957261)) (node (lf 16980091067) (lf 9371954909019137376334) (lf 16980091067) (lf 16980091067)) (node (lf 909411) (lf 5903633721598635327502) (lf 909411) (lf 909411)) (node (lf 3375481) (lf 101160975843384) (lf 3375481) (lf 3375481))) (node (node (lf 3959644179) (lf 918833285130780716) (lf 3959644179) (lf 3959644179)) (node (lf 5973352521) (lf 1130491477466808342) (lf 5973352521) (lf 5973352521)) (node (lf 2056437) (lf 7674566191972782178324) (lf 2056437) (lf 2056437)) (lf 117656804573228)) (node (node (lf 15100813471) (lf 1144016568389681198) (lf 15100813471) (lf 15100813471)) (node (lf 12396644407632502259728) (lf 1022431476971077688) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140204511772894) (lf 846759197478977558) (lf 140204511772894) (lf 140204511772894)) (lf 1144026464464650316))) (node (node (node (lf 335889) (lf 123151745204252) (lf 335889) (lf 335889)) (node (lf 103916265447573) (lf 8265060181606887161914) (lf 103916265447573) (lf 103916265447573)) (node (lf 123710025212065) (lf 6936696424625011425292) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293511) (lf 1044923081460006944) (lf 3293511) (lf 3293511))) (node (node (lf 83417800140907063963435012) (lf 837756396002263070) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685090977) (lf 9372081019704308629600) (lf 12685090977) (lf 12685090977)) (node (lf 1859787) (lf 6789122473134578204686) (lf 1859787) (lf 1859787)) (node (lf 3178881) (lf 990900782289698876) (lf 3178881) (lf 3178881))) (node (node (lf 18143888187405) (lf 1008908577555300396) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758980291) (lf 1022420479841370138) (lf 13758980291) (lf 13758980291)) (node (lf 1024117) (lf 999900282278576148) (lf 1024117) (lf 1024117)) (lf 117656804573230)) (node (node (lf 88255274414891845003001860) (lf 1135033558256893998) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430134419) (lf 124807857881150) (lf 14430134419) (lf 14430134419)) (node (lf 3211529) (lf 720660608680460314) (lf 3211529) (lf 3211529)) (lf 1035951068658057312))) (node (node (node (lf 11476770955) (lf 1035940071326973980) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 9298167921729048674362) (lf 1515577) (lf 1515577)) (node (lf 1859747) (lf 8560036924712169029644) (lf 1859747) (lf 1859747)) (node (lf 3490135) (lf 828752495550857252) (lf 3490135) (lf 3490135))) (node (node (lf 118208171548823) (lf 8486421095098641645598) (lf 118208171548823) (lf 118208171548823)) (node (lf 13490495683) (lf 1022425976460066828) (lf 13490495683) (lf 13490495683)) (node (lf 16980484325) (lf 990893082621181966) (lf 16980484325) (lf 16980484325)) (node (lf 126452897726492) (lf 14898888766) (lf 126452897726492) (lf 126452897726492))) (node (node (lf 34636696870935) (lf 1035945568885194796) (lf 34636696870935) (lf 34636696870935)) (node (lf 121509793849485) (lf 124805307678752) (lf 121509793849485) (lf 121509793849485)) (node (lf 974903) (lf 122060555845652) (lf 974903) (lf 974903)) (lf 1008905281637974068)) (node (node (lf 126455045701766) (lf 7600977391653600460852) (lf 126455045701766) (lf 126455045701766)) (node (lf 12618104419557713788998) (lf 124809335406672) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3211543) (lf 7674692296060883664922) (lf 3211543) (lf 3211543)) (lf 1144052852877934716)))) (node (node (node (node (lf 1138823) (lf 126450682658844) (lf 1138823) (lf 1138823)) (node (lf 90673421238057828838834188) (lf 927843783054671926) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 190221015138330) (lf 5903624713299868942348) (lf 190221015138330) (lf 190221015138330)) (node (lf 3440941) (lf 738678305724858400) (lf 3440941) (lf 3440941))) (node (node (lf 81604190059559036492267526) (lf 1144052852273938460) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1548349) (lf 9298185946023162839116) (lf 1548349) (lf 1548349)) (node (lf 8781695141208057757862) (lf 120955675017228) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391851) (lf 91265371193382) (lf 3391851) (lf 3391851))) (node (node (lf 12416393367) (lf 9371981904228622581790) (lf 12416393367) (lf 12416393367)) (node (lf 8486430125394151096454) (lf 138003608616974) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857723298000) (lf 6125012668180596998164) (lf 130857723298000) (lf 130857723298000)) (lf 1134993975837704197)) (node (node (lf 18144022470681) (lf 113254932594734) (lf 18144022470681) (lf 18144022470681)) (node (lf 122609573945543) (lf 1022418281623388198) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056379) (lf 6936714444521079078934) (lf 2056379) (lf 2056379)) (lf 927843786880041018))) (node (node (node (lf 1351813) (lf 918833285130780700) (lf 1351813) (lf 1351813)) (node (lf 12550824083) (lf 1035945568885194806) (lf 12550824083) (lf 12550824083)) (node (lf 1144037465621446862) (lf 6051225687487578062860) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3473723) (lf 7231970441589584003104) (lf 3473723) (lf 3473723))) (node (node (lf 1812111379) (lf 963857187447619614) (lf 1812111379) (lf 1812111379)) (node (lf 34638576148527) (lf 8486511197877514797142) (lf 34638576148527) (lf 34638576148527)) (node (lf 811051) (lf 675618013592076302) (lf 811051) (lf 811051)) (node (lf 3219847) (lf 120958627807288) (lf 3219847) (lf 3219847))) (node (node (lf 837756402512576650) (lf 1035926877187244076) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14027399367) (lf 1022420479572934678) (lf 14027399367) (lf 14027399367)) (node (lf 2056439) (lf 8560009907512451268628) (lf 2056439) (lf 2056439)) (lf 126452897726508)) (node (node (lf 11208532131) (lf 1135019264605519918) (lf 11208532131) (lf 11208532131)) (node (lf 14027448521) (lf 1044959920468590648) (lf 14027448521) (lf 14027448521)) (node (lf 8523849825) (lf 82469278171158) (lf 8523849825) (lf 8523849825)) (lf 1135020364855738446))) (node (node (node (lf 1253511) (lf 139646432886812) (lf 1253511) (lf 1253511)) (node (lf 9002857885867424759956) (lf 9371864826031473524794) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709958095008) (lf 990879888347234316) (lf 123709958095008) (lf 123709958095008)) (node (lf 3359055) (lf 990900780410650656) (lf 3359055) (lf 3359055))) (node (node (lf 10268876947) (lf 1134993975837900830) (lf 10268876947) (lf 10268876947)) (node (lf 4765294659) (lf 1022395190134030348) (lf 4765294659) (lf 4765294659)) (node (lf 1663147) (lf 720654011610693646) (lf 1663147) (lf 1663147)) (node (lf 8925839388) (lf 999913479102660668) (lf 8925839388) (lf 8925839388))) (node (node (lf 10478020867438799962132) (lf 1144016568389681196) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 927853687049044106) (lf 1022431474957811738) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389566517) (lf 990895282047123476) (lf 8389566517) (lf 8389566517)) (lf 126452897726510)) (node (node (lf 1026919682161262724) (lf 918833285130797108) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16443482309) (lf 16846143550) (lf 16443482309) (lf 16443482309)) (node (lf 3178765) (lf 6789149501329412243482) (lf 3178765) (lf 3178765)) (lf 1144037459715145824))) (node (node (node (lf 13624270987) (lf 1008919572671741980) (lf 13624270987) (lf 13624270987)) (node (lf 12416614552) (lf 9371972912422530613306) (lf 12416614552) (lf 12416614552)) (node (lf 107598678076773038304280612) (lf 990893082486964236) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359067) (lf 120957285416996) (lf 3359067) (lf 3359067))) (node (node (lf 963853893275631750) (lf 8265069173412979130398) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15369576645) (lf 138003474382860) (lf 15369576645) (lf 15369576645)) (node (lf 7449927759) (lf 990895281644470286) (lf 7449927759) (lf 7449927759)) (node (lf 138547525812252) (lf 7674737355146901635140) (lf 138547525812252) (lf 138547525812252))) (node (node (lf 88521357615255) (lf 1035951066443415596) (lf 88521357615255) (lf 88521357615255)) (node (lf 130306155323533) (lf 1022431475360464928) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798679) (lf 6936669408524805292054) (lf 7986798679) (lf 7986798679)) (lf 1135006071204577332)) (node (node (lf 3825541157) (lf 8486421107193269551156) (lf 3825541157) (lf 3825541157)) (node (lf 122609976631447) (lf 15235514456) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326231) (lf 882790193923866650) (lf 3326231) (lf 3326231)) (lf 918821190502694940))))) (node (node (node (node (node (lf 90119) (lf 1035914782559158300) (lf 90119) (lf 90119)) (node (lf 3020251171) (lf 9298086853637220974644) (lf 3020251171) (lf 3020251171)) (node (lf 999917328870719638) (lf 127558584336488) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211553) (lf 1044919782925123610) (lf 3211553) (lf 3211553))) (node (node (lf 42334217805837) (lf 1035945568885194780) (lf 42334217805837) (lf 42334217805837)) (node (lf 11584834534455803985946) (lf 8265069198701746569292) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9003074085041039229124) (lf 990895281510252556) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3539291) (lf 1044956070835716132) (lf 3539291) (lf 3539291))) (node (node (lf 2214797335) (lf 8265105202209998159902) (lf 2214797335) (lf 2214797335)) (node (lf 98530627489893313900199942) (lf 1130485979371716622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958119) (lf 1044913185855569934) (lf 1958119) (lf 1958119)) (node (lf 86870478667806) (lf 1044942872669519940) (lf 86870478667806) (lf 86870478667806))) (node (node (lf 87421577519247) (lf 1144039658134208556) (lf 87421577519247) (lf 87421577519247)) (node (lf 8707800064226900869260) (lf 138003608764448) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577781975) (lf 8559982887014198624278) (lf 16577781975) (lf 16577781975)) (lf 113258757996598))) (node (node (node (lf 1597579) (lf 102258474074140) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594852366) (lf 1144016568389681206) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138553499295948) (lf 666609716570521612) (lf 138553499295948) (lf 138553499295948)) (node (lf 3522863) (lf 747685504979615776) (lf 3522863) (lf 3522863))) (node (node (lf 927828394254614662) (lf 927828389891768350) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 68723570860077) (lf 8265105228598277226574) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274537) (lf 5534689832924518449166) (lf 7047274537) (lf 7047274537)) (node (lf 3482023) (lf 1044926379995103270) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 117653515911212) (lf 1269787) (lf 1269787)) (node (lf 4899528773) (lf 1022420479438716948) (lf 4899528773) (lf 4899528773)) (node (lf 974931) (lf 990876590349172756) (lf 974931) (lf 974931)) (lf 9060073516)) (node (node (lf 10625473221738958618640) (lf 139646432886830) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 131406606491791) (lf 124805710544934) (lf 131406606491791) (lf 131406606491791)) (node (lf 1139548161054572732) (lf 990883187553255446) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 1135009369739460666))) (node (node (node (lf 581639) (lf 1035926877187244060) (lf 581639) (lf 581639)) (node (lf 31339638464533) (lf 1135032458745249846) (lf 31339638464533) (lf 31339638464533)) (node (lf 1144036915261587614) (lf 693631314334793740) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3547567) (lf 999902482107170848) (lf 3547567) (lf 3547567))) (node (node (lf 12013707411) (lf 1144001175226794014) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705567) (lf 9298194958719975735382) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056429) (lf 6789095451536813932558) (lf 2056429) (lf 2056429)) (node (lf 3506557) (lf 891816085010497596) (lf 3506557) (lf 3506557))) (node (node (lf 837756402512576650) (lf 123151745204268) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1044949476249747652) (lf 124809334931478) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2056403) (lf 990883187419037716) (lf 2056403) (lf 2056403)) (lf 98964972404782)) (node (node (lf 12013887651) (lf 1135024762163740718) (lf 12013887651) (lf 12013887651)) (node (lf 1008921229322191048) (lf 1130517868296405052) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260675) (lf 120956346105878) (lf 3260675) (lf 3260675)) (lf 1135024762163740677))) (node (node (node (lf 109961364422788) (lf 1026922976333217820) (lf 109961364422788) (lf 109961364422788)) (node (lf 34638441930775) (lf 9371873833230728282170) (lf 34638441930775) (lf 34638441930775)) (node (lf 827491) (lf 738667308863750156) (lf 827491) (lf 827491)) (node (lf 3178833) (lf 122056528822304) (lf 3178833) (lf 3178833))) (node (node (lf 47832447049751) (lf 8486340030305348829214) (lf 47832447049751) (lf 47832447049751)) (node (lf 14161633475) (lf 1022407284762116108) (lf 14161633475) (lf 14161633475)) (node (lf 7315693613) (lf 999889286759481358) (lf 7315693613) (lf 7315693613)) (node (lf 102263641554972) (lf 1044956072446328892) (lf 102263641554972) (lf 102263641554972))) (node (node (lf 18144022454295) (lf 963883575726948396) (lf 18144022454295) (lf 18144022454295)) (node (lf 12249124497688531386380) (lf 138003608715290) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007269) (lf 120956211675156) (lf 2007269) (lf 2007269)) (lf 139646903238702)) (node (node (lf 56628540203047) (lf 7527109350565335220276) (lf 56628540203047) (lf 56628540203047)) (node (lf 120960373522580) (lf 124809469526084) (lf 120960373522580) (lf 120960373522580)) (node (lf 3211535) (lf 828746997992718362) (lf 3211535) (lf 3211535)) (lf 1144039658604183652)))) (node (node (node (node (lf 286739) (lf 98959536521244) (lf 286739) (lf 286739)) (node (lf 12550758563) (lf 9371909858729212428340) (lf 12550758563) (lf 12550758563)) (node (lf 9076798001593970114710) (lf 6051171644292049518604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178789) (lf 120956614541338) (lf 3178789) (lf 3178789))) (node (node (lf 112159649513604) (lf 1035951066443415580) (lf 112159649513604) (lf 112159649513604)) (node (lf 103916399583387) (lf 8486466156383682871372) (lf 103916399583387) (lf 103916399583387)) (node (lf 57731273252903) (lf 76971720032268) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424613) (lf 7674674288259443916838) (lf 3424613) (lf 3424613))) (node (node (lf 3825410069) (lf 8486511167091189219358) (lf 3825410069) (lf 3825410069)) (node (lf 118210990497987) (lf 1022407284896333838) (lf 118210990497987) (lf 118210990497987)) (node (lf 16040911055) (lf 6789077440436839301140) (lf 16040911055) (lf 16040911055)) (node (lf 837756401169678366) (lf 122059750047824) (lf 837756401169678366) (lf 837756401169678366))) (node (node (lf 720663361889681550) (lf 837768490630152238) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1695823) (lf 1022420480512458788) (lf 1695823) (lf 1695823)) (node (lf 860249) (lf 720658407912374294) (lf 860249) (lf 860249)) (lf 125353251864630))) (node (node (node (lf 7158066364012550996100) (lf 123151745138716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959857203) (lf 1135019264605519926) (lf 3959857203) (lf 3959857203)) (node (lf 140202833862863) (lf 6124994649384040972300) (lf 140202833862863) (lf 140202833862863)) (node (lf 3408183) (lf 828750296527601696) (lf 3408183) (lf 3408183))) (node (node (lf 2214731791) (lf 1134993975837818910) (lf 2214731791) (lf 2214731791)) (node (lf 68723570810909) (lf 9371909873022863589454) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108541542600) (lf 666610814337318926) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473779) (lf 999902483717783608) (lf 3473779) (lf 3473779))) (node (node (lf 1946378251) (lf 139646432821292) (lf 1946378251) (lf 1946378251)) (node (lf 5436416069) (lf 1022401787874983958) (lf 5436416069) (lf 5436416069)) (node (lf 679987) (lf 6789122476433113088020) (lf 679987) (lf 679987)) (lf 102263641554988)) (node (node (lf 10625756950164884619280) (lf 1008908577555300398) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8781650092566125265038) (lf 101161714040888) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1720444884563640382) (lf 7674674279463350894614) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1035940073541779532))) (node (node (node (lf 1630343) (lf 112155286749212) (lf 1630343) (lf 1630343)) (node (lf 93091568025196665124454420) (lf 1144052852273938486) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510288929) (lf 6051252709085342334988) (lf 6510288929) (lf 6510288929)) (node (lf 3162439) (lf 87966836310048) (lf 3162439) (lf 3162439))) (node (node (lf 7748434236364146507923) (lf 8412526032412612132894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216607263) (lf 9371972933313251541088) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056431) (lf 990876589946519566) (lf 2056431) (lf 2056431)) (node (lf 3473791) (lf 122058407657532) (lf 3473791) (lf 3473791))) (node (node (lf 15944730714125) (lf 918836583665713196) (lf 15944730714125) (lf 15944730714125)) (node (lf 630859) (lf 1130491477735243802) (lf 630859) (lf 630859)) (node (lf 1728691) (lf 7674674278363839266836) (lf 1728691) (lf 1728691)) (lf 102263641554990)) (node (node (lf 55528357437477) (lf 1035953265466703918) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 138003474776124) (lf 1728707) (lf 1728707)) (node (lf 3514795) (lf 6936696432321592819738) (lf 3514795) (lf 3514795)) (lf 1144031962157006934))) (node (node (node (lf 1812062219) (lf 927853678659469340) (lf 1812062219) (lf 1812062219)) (node (lf 93696104730989123407855638) (lf 9371909862027747311674) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876195) (lf 747674508118507532) (lf 1876195) (lf 1876195)) (node (lf 3408215) (lf 6789149506826970382372) (lf 3408215) (lf 3408215))) (node (node (lf 84023517546408279848181766) (lf 7896125284738862252062) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11953832472922519257092) (lf 1130506869958737932) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941733) (lf 6936804512115580141582) (lf 1941733) (lf 1941733)) (node (lf 123154362794012) (lf 120960238354494) (lf 123154362794012) (lf 123154362794012))) (node (node (lf 34636831121431) (lf 1144027563506122796) (lf 34636831121431) (lf 34636831121431)) (node (lf 114912724082829) (lf 1022418281220735008) (lf 114912724082829) (lf 114912724082829)) (node (lf 1040503) (lf 120956211888148) (lf 1040503) (lf 1040503)) (lf 837768495663366196)) (node (node (lf 11208507526) (lf 8486340042399976734772) (lf 11208507526) (lf 11208507526)) (node (lf 134155184144532) (lf 124809469542470) (lf 134155184144532) (lf 134155184144532)) (node (lf 3227925) (lf 999900282681229338) (lf 3227925) (lf 3227925)) (lf 1144040758115811430)))) (node (node (node (node (lf 1138821) (lf 113254932512796) (lf 1138821) (lf 1138821)) (node (lf 11068316684945203691532) (lf 9298194940028278063156) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 23220338714) (lf 639588118806249484) (lf 23220338714) (lf 23220338714)) (node (lf 3211559) (lf 1044957169676255258) (lf 3211559) (lf 3211559))) (node (node (lf 43433863553039) (lf 1144039658134208540) (lf 43433863553039) (lf 43433863553039)) (node (lf 1126003273486385306) (lf 8486511192379956658252) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 128108608413863) (lf 882782498684698636) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457383) (lf 990895283255083046) (lf 3457383) (lf 3457383))) (node (node (lf 5973155865) (lf 9298185920734395400222) (lf 5973155865) (lf 5973155865)) (node (lf 127008023044291) (lf 1022431474152505358) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941737) (lf 675621313871790100) (lf 1941737) (lf 1941737)) (node (lf 1008893187010068510) (lf 127558113624152) (lf 1008893187010068510) (lf 1008893187010068510))) (node (node (lf 999887088878010510) (lf 1135006070465789998) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12322920480632667160590) (lf 1022431475628900388) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13872483031964266987576) (lf 990879889018322966) (lf 13872483031964266987576) (lf 13872483031964266987576)) (lf 139646903238710))) (node (node (node (lf 565253) (lf 139646432821276) (lf 565253) (lf 565253)) (node (lf 12148170915) (lf 1135020364117164086) (lf 12148170915) (lf 12148170915)) (node (lf 122609976598687) (lf 990874390789013516) (lf 122609976598687) (lf 122609976598687)) (node (lf 3359035) (lf 999900283083882528) (lf 3359035) (lf 3359035))) (node (node (lf 5436088337) (lf 837756396002197534) (lf 5436088337) (lf 5436088337)) (node (lf 139100906021045) (lf 9298185947122674466894) (lf 139100906021045) (lf 139100906021045)) (node (lf 909387) (lf 6124994650483552600078) (lf 909387) (lf 909387)) (node (lf 3424633) (lf 120958627594296) (lf 3424633) (lf 3424633))) (node (node (lf 3959644171) (lf 927840484519739436) (lf 3959644171) (lf 3959644171)) (node (lf 7047094345) (lf 1022407285433204758) (lf 7047094345) (lf 7047094345)) (node (lf 2007267) (lf 720657310145576980) (lf 2007267) (lf 2007267)) (lf 123154228576300)) (node (node (lf 15100813465) (lf 963882476215304238) (lf 15100813465) (lf 15100813465)) (node (lf 12396644407632368042000) (lf 124806918504504) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140204511707358) (lf 990895282181341206) (lf 140204511707358) (lf 140204511707358)) (lf 963883579015348302))) (node (node (node (lf 598033) (lf 125351036895260) (lf 598033) (lf 598033)) (node (lf 101716973625493) (lf 8412634134196832010298) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025113761) (lf 720652910354235404) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342663) (lf 882793493800976416) (lf 3342663) (lf 3342663))) (node (node (lf 10182728842672787832836) (lf 918821190502891550) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548449) (lf 9298194966416557129828) (lf 1548449) (lf 1548449)) (node (lf 1859755) (lf 6936696425724523053070) (lf 1859755) (lf 1859755)) (node (lf 3244417) (lf 999907981544439868) (lf 3244417) (lf 3244417))) (node (node (lf 33537319477269) (lf 1026922976333217836) (lf 33537319477269) (lf 33537319477269)) (node (lf 13758980235) (lf 1130506870898262042) (lf 13758980235) (lf 13758980235)) (node (lf 958565) (lf 8560117993903508357140) (lf 958565) (lf 958565)) (lf 123154228576302)) (node (node (lf 125906229436579) (lf 1144040757645852718) (lf 125906229436579) (lf 125906229436579)) (node (lf 14832787653) (lf 15234433086) (lf 14832787653) (lf 14832787653)) (node (lf 3227913) (lf 990879889286758426) (lf 3227913) (lf 3227913)) (lf 1135030260326170720))) (node (node (node (lf 13624254603) (lf 1135019264605519900) (lf 13624254603) (lf 13624254603)) (node (lf 3825655861) (lf 9371954898024021098554) (lf 3825655861) (lf 3825655861)) (node (lf 1876069) (lf 6936804511016068513804) (lf 1876069) (lf 1876069)) (node (lf 3178841) (lf 990893084097576996) (lf 3178841) (lf 3178841))) (node (node (lf 118208171532435) (lf 9298077834343338311710) (lf 118208171532435) (lf 118208171532435)) (node (lf 13758931139) (lf 1022431474018287628) (lf 13758931139) (lf 13758931139)) (node (lf 15906676941) (lf 999900281875922958) (lf 15906676941) (lf 15906676941)) (node (lf 138546786828293) (lf 127550328864830) (lf 138546786828293) (lf 138546786828293))) (node (node (lf 34636696870927) (lf 1135024762163740716) (lf 34636696870927) (lf 34636696870927)) (node (lf 121510062301381) (lf 137999447212064) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523800679) (lf 5903651740395191353366) (lf 8523800679) (lf 8523800679)) (lf 1026919680013271092)) (node (node (lf 2751782949) (lf 7896125296833490157620) (lf 2751782949) (lf 2751782949)) (node (lf 12618104419557713788950) (lf 124809469624400) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227927) (lf 846761398247063578) (lf 3227927) (lf 3227927)) (lf 86864371630108)))) (node (node (node (node (lf 1204359) (lf 138546786959388) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856010252) (lf 963872580610506806) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15101305037) (lf 6124985642184786214924) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 8560027928508030550048) (lf 3457325) (lf 3457325))) (node (node (lf 81605370651179753903570950) (lf 86864505962526) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33539064504365) (lf 9371972922318135263308) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076870067985174806694) (lf 122055186645004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457387) (lf 120957419634726) (lf 3457387) (lf 3457387))) (node (node (lf 10805780629) (lf 9372080983420424912926) (lf 10805780629) (lf 10805780629)) (node (lf 8486466154191170060422) (lf 1022401787740766228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 958563) (lf 6789095454835348815892) (lf 958563) (lf 958563)) (lf 1134993976576671774)) (node (node (lf 18144022470673) (lf 117653515976750) (lf 18144022470673) (lf 18144022470673)) (node (lf 114912858267791) (lf 1022420480646676518) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072701) (lf 738672806421889046) (lf 2072701) (lf 2072701)) (lf 963872583899070522))) (node (node (node (lf 1613957) (lf 927840484519739420) (lf 1613957) (lf 1613957)) (node (lf 837768498751226002) (lf 1135024762163740726) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1008928926440472734) (lf 6125012663782550487052) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3506491) (lf 7305757417884556427296) (lf 3506491) (lf 3506491))) (node (node (lf 3422724115) (lf 1008893184392413214) (lf 3422724115) (lf 3422724115)) (node (lf 34638576148511) (lf 9298167937122211463254) (lf 34638576148511) (lf 34638576148511)) (node (lf 614443) (lf 675618015336906766) (lf 614443) (lf 614443)) (node (lf 3375485) (lf 122058139435064) (lf 3375485) (lf 3375485))) (node (node (lf 86871821664394) (lf 1135006070465789996) (lf 86871821664394) (lf 86871821664394)) (node (lf 15638012103) (lf 1022424877619511318) (lf 15638012103) (lf 15638012103)) (node (lf 2023651) (lf 738671706910261268) (lf 2023651) (lf 2023651)) (lf 138547391594540)) (node (node (lf 11476967587) (lf 1144026463994478638) (lf 11476967587) (lf 11476967587)) (node (lf 15101206735) (lf 138001326260284) (lf 15101206735) (lf 15101206735)) (node (lf 1040481) (lf 120956345892886) (lf 1040481) (lf 1040481)) (lf 1144027564110495822))) (node (node (node (lf 1646727) (lf 918836583665713180) (lf 1646727) (lf 1646727)) (node (lf 9002839869819446395028) (lf 7896134307331279798330) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1013431976714698912) (lf 999887087601975308) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408207) (lf 936836689329520672) (lf 3408207) (lf 3408207))) (node (node (lf 12147925139) (lf 1144001175226859550) (lf 12147925139) (lf 12147925139)) (node (lf 13356277955) (lf 1022398488668962828) (lf 13356277955) (lf 13356277955)) (node (lf 9224444023323630321834) (lf 990879888481452046) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 98964972404764) (lf 120958896242748) (lf 98964972404764) (lf 98964972404764))) (node (node (lf 10478020867438799962124) (lf 963882476215304236) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1679437) (lf 124804905238554) (lf 1679437) (lf 1679437)) (node (lf 7852564533) (lf 999902481301864468) (lf 7852564533) (lf 7852564533)) (lf 138546786975749)) (node (node (lf 125356406513796) (lf 963869282075590708) (lf 125356406513796) (lf 125356406513796)) (node (lf 14832672917) (lf 1022425980218163268) (lf 14832672917) (lf 14832672917)) (node (lf 3195149) (lf 6936723453919357091866) (lf 3195149) (lf 3195149)) (lf 1035953267547095140))) (node (node (node (lf 11476885643) (lf 1035941170838618140) (lf 11476885643) (lf 11476885643)) (node (lf 1531963) (lf 9298194943326812946490) (lf 1531963) (lf 1531963)) (node (lf 107598678076771388835266596) (lf 999900281741705228) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391835) (lf 122056797044772) (lf 3391835) (lf 3391835))) (node (node (lf 963857191877664902) (lf 8412643126002923978782) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 15369609413) (lf 124809469067276) (lf 15369609413) (lf 15369609413)) (node (lf 7449927727) (lf 78071231660046) (lf 7449927727) (lf 7449927727)) (node (lf 139646903238684) (lf 891820484265033796) (lf 139646903238684) (lf 139646903238684))) (node (node (lf 122606352326811) (lf 1135030259721961516) (lf 122606352326811) (lf 122606352326811)) (node (lf 121509793800333) (lf 124805307891744) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798647) (lf 693636810148102166) (lf 7986798647) (lf 7986798647)) (lf 1144013270325116980)) (node (node (lf 7046766629) (lf 9298077846437966217268) (lf 7046766629) (lf 7046766629)) (node (lf 135804653068487) (lf 15235530840) (lf 135804653068487) (lf 135804653068487)) (node (lf 3375389) (lf 936833390257618970) (lf 3375389) (lf 3375389)) (lf 927828389891653660))))) (node (node (node (node (node (lf 548871) (lf 1134993975837704220) (lf 548871) (lf 548871)) (node (lf 3959791659) (lf 9371873829932193398836) (lf 3959791659) (lf 3959791659)) (node (lf 1108007568553951382) (lf 127558584352872) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244321) (lf 936833390794637338) (lf 3244321) (lf 3244321))) (node (node (lf 80999653353768227677749252) (lf 1135024762163740700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11584825526706189451290) (lf 9298086866831360507980) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9003074085041039229092) (lf 999902480764993548) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3318163) (lf 6936804525309719674918) (lf 3318163) (lf 3318163))) (node (node (lf 3825410071) (lf 9298122870339612098590) (lf 3825410071) (lf 3825410071)) (node (lf 98531217785703672605851654) (lf 1130488178395004942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2089199) (lf 122060555796494) (lf 2089199) (lf 2089199)) (node (lf 86870344515614) (lf 936857580050448454) (lf 86870344515614) (lf 86870344515614))) (node (node (lf 122606218076311) (lf 1135033558256893996) (lf 122606218076311) (lf 122606218076311)) (node (lf 8707854109071898132620) (lf 1044959918857977888) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654554501334) (lf 6125039690877872898070) (lf 139654554501334) (lf 139654554501334)) (lf 117656670355510))) (node (node (node (lf 1335443) (lf 112155286683676) (lf 1335443) (lf 1335443)) (node (lf 91277957943849737030778894) (lf 927853678659469366) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123710025162959) (lf 990873291277369356) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375413) (lf 990883188224344096) (lf 3375413) (lf 3375413))) (node (node (lf 113259295359110) (lf 963857187447603230) (lf 113259295359110) (lf 113259295359110)) (node (lf 68723570860061) (lf 8412679181188222074958) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257893) (lf 5903624714399380570126) (lf 15638257893) (lf 15638257893)) (node (lf 3359091) (lf 846777889176649784) (lf 3359091) (lf 3359091))) (node (node (lf 32437673631771) (lf 123151745138732) (lf 32437673631771) (lf 32437673631771)) (node (lf 5436416071) (lf 1022424877485293588) (lf 5436416071) (lf 5436416071)) (node (lf 974899) (lf 999883789603913748) (lf 974899) (lf 974899)) (lf 98965106622508)) (node (node (lf 87046200935750735069642768) (lf 918836583665713198) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8191291231262545068174) (lf 124809335062566) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1139548160517701820) (lf 8560036930209727168534) (lf 1139548160517701820) (lf 1139548160517701820)) (lf 1144016568860000314))) (node (node (node (lf 1171591) (lf 1135006070465789980) (lf 1171591) (lf 1171591)) (node (lf 33538661720085) (lf 1144039658134208566) (lf 33538661720085) (lf 33538661720085)) (node (lf 1843297) (lf 990876589812301836) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 8560136014899087638560) (lf 3195205) (lf 3195205))) (node (node (lf 10403111059) (lf 6862999530218191224862) (lf 10403111059) (lf 10403111059)) (node (lf 34638307647519) (lf 9371981935014948159574) (lf 34638307647519) (lf 34638307647519)) (node (lf 1941707) (lf 6936669404126758780942) (lf 1941707) (lf 1941707)) (node (lf 3383707) (lf 936852081955291196) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236565) (lf 125351036895276) (lf 18143888236565) (lf 18143888236565)) (node (lf 1663051) (lf 124809469149206) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 999890386673778708) (lf 2056371) (lf 2056371)) (lf 8925921326)) (node (node (lf 8338730055520019054755) (lf 1144031961552699438) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 712787) (lf 124807186939964) (lf 712787) (lf 712787)) (node (lf 3326211) (lf 122055857733654) (lf 3326211) (lf 3326211)) (lf 1135024762768031830))) (node (node (node (lf 1138699) (lf 1035930175722176540) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 8265105217603160948794) (lf 31339772698647) (lf 31339772698647)) (node (lf 843875) (lf 7231862344203410636812) (lf 843875) (lf 843875)) (node (lf 3244369) (lf 1044923081460219936) (lf 3244369) (lf 3244369))) (node (node (lf 84022336846697872777953286) (lf 9297996769550045495326) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8338874188302428700867) (lf 1022408384273760268) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8389501005) (lf 747675607630135310) (lf 8389501005) (lf 8389501005)) (node (lf 112159112134684) (lf 120959567183934) (lf 112159112134684) (lf 112159112134684))) (node (node (lf 18144022454287) (lf 1008919572671741996) (lf 18144022454287) (lf 18144022454287)) (node (lf 12249124496039062568972) (lf 1044959918455324698) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443547829) (lf 122055723302932) (lf 16443547829) (lf 16443547829)) (lf 139647037456430)) (node (node (lf 88859811084653856798556166) (lf 7600896326860307644468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 134155184259220) (lf 1044959921273897028) (lf 134155184259220) (lf 134155184259220)) (node (lf 3244303) (lf 7674674281662374150170) (lf 3244303) (lf 3244303)) (lf 1144039658738401380)))) (node (node (node (node (lf 548883) (lf 3624239132) (lf 548883) (lf 548883)) (node (lf 12550758539) (lf 9298167918430513791028) (lf 12550758539) (lf 12550758539)) (node (lf 6510288983) (lf 6124958620587021942796) (lf 6510288983) (lf 6510288983)) (node (lf 3195173) (lf 122056126169114) (lf 3195173) (lf 3195173))) (node (node (lf 13691363460) (lf 1135030259721961500) (lf 13691363460) (lf 13691363460)) (node (lf 102816351084699) (lf 9298122895628379537484) (lf 102816351084699) (lf 102816351084699)) (node (lf 108203214782563847118798918) (lf 120955674804236) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457381) (lf 990893084231794726) (lf 3457381) (lf 3457381))) (node (node (lf 5972893717) (lf 9298167906335885885470) (lf 5972893717) (lf 5972893717)) (node (lf 118211393167559) (lf 1022408384407977998) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114718415) (lf 6936651393026784149524) (lf 17114718415) (lf 17114718415)) (node (lf 918821194462494750) (lf 1044949469739286608) (lf 918821194462494750) (lf 918821194462494750))) (node (node (lf 8191075032088930599054) (lf 918833285130780718) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535523106831) (lf 124805576114212) (lf 44535523106831) (lf 44535523106831)) (node (lf 860217) (lf 7305631311597431685142) (lf 860217) (lf 860217)) (lf 126452897726518))) (node (node (node (lf 106501) (lf 125351036829724) (lf 106501) (lf 106501)) (node (lf 3557187603) (lf 1144026463994478646) (lf 3557187603) (lf 3557187603)) (node (lf 123710025097375) (lf 6936651388628737638412) (lf 123710025097375) (lf 123710025097375)) (node (lf 3424567) (lf 7674674284960909033504) (lf 3424567) (lf 3424567))) (node (node (lf 5435957263) (lf 1144001175226777630) (lf 5435957263) (lf 5435957263)) (node (lf 68723570745373) (lf 8412724217184495861838) (lf 68723570745373) (lf 68723570745373)) (node (lf 893003) (lf 990873291411587086) (lf 893003) (lf 893003)) (node (lf 3506547) (lf 8560136028093227171896) (lf 3506547) (lf 3506547))) (node (node (lf 3959660571) (lf 98959670804524) (lf 3959660571) (lf 3959660571)) (node (lf 5973286981) (lf 1130488178931875862) (lf 5973286981) (lf 5973286981)) (node (lf 13651122103079349665842) (lf 6936696429023057936404) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 112159246352428)) (node (node (lf 10625756950164750401552) (lf 1035930175722176558) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1712209) (lf 124806918291512) (lf 1712209) (lf 1712209)) (node (lf 1148555360443678942) (lf 990893083158052886) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 1135019265209892940))) (node (node (node (lf 139271) (lf 113254932594716) (lf 139271) (lf 139271)) (node (lf 101716973740181) (lf 7600977394952135344186) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223393) (lf 6125039685380314759180) (lf 6510223393) (lf 6510223393)) (node (lf 3211591) (lf 120957016981536) (lf 3211591) (lf 3211591))) (node (node (lf 1220629) (lf 9297969747952281223198) (lf 1220629) (lf 1220629)) (node (lf 11732412989545260630046) (lf 9298194964217533874272) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1958091) (lf 999883789201260558) (lf 1958091) (lf 1958091)) (node (lf 3506559) (lf 1044938474622795836) (lf 3506559) (lf 3506559))) (node (node (lf 33537051025429) (lf 927843783054671916) (lf 33537051025429) (lf 33537051025429)) (node (lf 647243) (lf 1022407285701640218) (lf 647243) (lf 647243)) (node (lf 9224480056518695862450) (lf 828743701202665492) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 112159246352430)) (node (node (lf 55528894341157) (lf 1135032458745249838) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728659) (lf 124809469460540) (lf 1728659) (lf 1728659)) (node (lf 3547567) (lf 720660606935629850) (lf 3547567) (lf 3547567)) (lf 1026943869269082208))) (node (node (node (lf 9597722763) (lf 963882476215304220) (lf 9597722763) (lf 9597722763)) (node (lf 93696104703966975552176150) (lf 8412724206189379584058) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1892579) (lf 747674509863337996) (lf 1892579) (lf 1892579)) (node (lf 3424599) (lf 747687704002871332) (lf 3424599) (lf 3424599))) (node (node (lf 87421443301523) (lf 8265060166213724373022) (lf 87421443301523) (lf 87421443301523)) (node (lf 11953940561512800755716) (lf 124803965501452) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 2072813) (lf 828740400922951694) (lf 2072813) (lf 2072813)) (node (lf 125353251864604) (lf 122059749982270) (lf 125353251864604) (lf 125353251864604))) (node (node (lf 34636831121423) (lf 1008923970718318636) (lf 34636831121423) (lf 34636831121423)) (node (lf 121509793849541) (lf 1022420480244023328) (lf 121509793849541) (lf 121509793849541)) (node (lf 974951) (lf 122055723515924) (lf 974951) (lf 974951)) (lf 837768495797583924)) (node (node (lf 126455045701766) (lf 9297996781644673400884) (lf 126455045701766) (lf 126455045701766)) (node (lf 1761367) (lf 1044959921408114758) (lf 1761367) (lf 1761367)) (node (lf 3277077) (lf 846761396502233114) (lf 3277077) (lf 3277077)) (lf 1144040758250029158)))) (node (node (node (node (lf 1204357) (lf 117653515894812) (lf 1204357) (lf 1204357)) (node (lf 11068532865973856059428) (lf 9372080995515052818484) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 23220273178) (lf 990869992742436876) (lf 23220273178) (lf 23220273178)) (node (lf 3309863) (lf 6936714450018637217824) (lf 3309863) (lf 3309863))) (node (node (lf 43432789794827) (lf 1135033558256893980) (lf 43432789794827) (lf 43432789794827)) (node (lf 9224218816401005428890) (lf 9298167931624653324364) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076870068535266394310) (lf 936825694213242892) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506535) (lf 891803990382592038) (lf 3506535) (lf 3506535))) (node (node (lf 10268893333) (lf 9371972897029367824414) (lf 10268893333) (lf 10268893333)) (node (lf 127008023109831) (lf 124804099932174) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941713) (lf 8559964871516177481748) (lf 1941713) (lf 1941713)) (node (lf 1026907583170199557) (lf 127558247841880) (lf 1026907583170199557) (lf 1026907583170199557))) (node (node (lf 999886538786652302) (lf 1144013269854748718) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 114912858300615) (lf 124805576327204) (lf 114912858300615) (lf 114912858300615)) (node (lf 2072827) (lf 999887088273063958) (lf 2072827) (lf 2072827)) (lf 139647037456438))) (node (node (node (lf 1155205) (lf 98959670804508) (lf 1155205) (lf 1155205)) (node (lf 12148170899) (lf 1144027563506122806) (lf 12148170899) (lf 12148170899)) (node (lf 140202699579551) (lf 8559964867118130970636) (lf 140202699579551) (lf 140202699579551)) (node (lf 3391803) (lf 8560118000500578123808) (lf 3391803) (lf 3391803))) (node (node (lf 1204243) (lf 918821190502826014) (lf 1204243) (lf 1204243)) (node (lf 16980091061) (lf 9298194954321929224270) (lf 16980091061) (lf 16980091061)) (node (lf 909355) (lf 6789077437138304417806) (lf 909355) (lf 909355)) (node (lf 3449251) (lf 1044936275599540280) (lf 3449251) (lf 3449251))) (node (node (lf 102815008776339) (lf 963869282075574316) (lf 102815008776339) (lf 102815008776339)) (node (lf 7047159881) (lf 1022408384944848918) (lf 7047159881) (lf 7047159881)) (node (lf 2007251) (lf 990879888884105236) (lf 2007251) (lf 2007251)) (lf 123154362794028)) (node (node (lf 123156108132504) (lf 1008918473160097838) (lf 123156108132504) (lf 123156108132504)) (node (lf 123709085573325) (lf 124809335210040) (lf 123709085573325) (lf 123709085573325)) (node (lf 1148555360443678942) (lf 999902481436082198) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 1008919575289135182))) (node (node (node (lf 598057) (lf 126450682740764) (lf 598057) (lf 598057)) (node (lf 6936804533563976614036) (lf 8486421110491804434490) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709890896033) (lf 7674566187574735667212) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375437) (lf 7674737335355692335136) (lf 3375437) (lf 3375437))) (node (node (lf 10182836929063844724740) (lf 963857187447685150) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515681) (lf 9372081021903331885156) (lf 1515681) (lf 1515681)) (node (lf 2056395) (lf 720654009865863182) (lf 2056395) (lf 2056395)) (node (lf 3342721) (lf 936852082492309564) (lf 3342721) (lf 3342721))) (node (node (lf 33537319477261) (lf 1035930175722176556) (lf 33537319477261) (lf 33537319477261)) (node (lf 13893198019) (lf 1022424877887946778) (lf 13893198019) (lf 13893198019)) (node (lf 958517) (lf 846758097967349780) (lf 958517) (lf 958517)) (lf 123154362794030)) (node (node (lf 98967120789636) (lf 1144052852273938478) (lf 98967120789636) (lf 98967120789636)) (node (lf 14832787605) (lf 16846127166) (lf 14832787605) (lf 14832787605)) (node (lf 3260681) (lf 999887088541499418) (lf 3260681) (lf 3260681)) (lf 1135030260460388448))) (node (node (node (lf 10403045515) (lf 1144026463994478620) (lf 10403045515) (lf 10403045515)) (node (lf 11511025036863824265240) (lf 8486529196882861523002) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 57731139018789) (lf 828739301411323916) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227993) (lf 846766894060372004) (lf 3227993) (lf 3227993))) (node (node (lf 711652314142883974) (lf 9371864810638310735902) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 15369543875) (lf 124803965714444) (lf 15369543875) (lf 15369543875)) (node (lf 16980484301) (lf 8560117990604973473806) (lf 16980484301) (lf 16980484301)) (node (lf 138547391594524) (lf 14899970110) (lf 138547391594524) (lf 138547391594524))) (node (node (lf 34636696838159) (lf 1144031961552699436) (lf 34636696838159) (lf 34636696838159)) (node (lf 114912724033677) (lf 1022424878290599968) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800663) (lf 6125012669280108625942) (lf 8523800663) (lf 8523800663)) (lf 1035926879268028468)) (node (node (lf 3825541159) (lf 8265060178308352278580) (lf 3825541159) (lf 3825541159)) (node (lf 12618104419007622332438) (lf 138003609157712) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277079) (lf 990895282449776666) (lf 3277079) (lf 3277079)) (lf 86864505847836)))) (node (node (node (node (lf 1335431) (lf 139646432804892) (lf 1335431) (lf 1335431)) (node (lf 34637770711055) (lf 1008908577555300406) (lf 34637770711055) (lf 34637770711055)) (node (lf 16980386013) (lf 6789068428839538032652) (lf 16980386013) (lf 16980386013)) (node (lf 3408175) (lf 6789149504627947126816) (lf 3408175) (lf 3408175))) (node (node (lf 81605370723237347941498886) (lf 810734797835304990) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33539064504349) (lf 9298194953222417596492) (lf 33539064504349) (lf 33539064504349)) (node (lf 1908841) (lf 1044912086343942156) (lf 1908841) (lf 1908841)) (node (lf 3506539) (lf 1044926379994890278) (lf 3506539) (lf 3506539))) (node (node (lf 12416393365) (lf 98959536537644) (lf 12416393365) (lf 12416393365)) (node (lf 8486466157489772093574) (lf 720657310883774484) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 958547) (lf 6936669407425293664276) (lf 958547) (lf 958547)) (lf 1144001175697211422)) (node (node (lf 53328528793629) (lf 123151745204270) (lf 53328528793629) (lf 53328528793629)) (node (lf 122609573945487) (lf 1022424878693253158) (lf 122609573945487) (lf 122609573945487)) (node (lf 1711436585663037500) (lf 6936723451720333836310) (lf 1711436585663037500) (lf 1711436585663037500)) (lf 1008908580038639674))) (node (node (node (lf 122887) (lf 963869282075574300) (lf 122887) (lf 122887)) (node (lf 1482805) (lf 1026943867054456886) (lf 1482805) (lf 1482805)) (node (lf 1144037465621446814) (lf 6789095450437302304780) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3522875) (lf 7674692299359418548256) (lf 3522875) (lf 3522875))) (node (node (lf 1812127763) (lf 1026907583170330654) (lf 1812127763) (lf 1812127763)) (node (lf 69823216705591) (lf 9371954913417183887446) (lf 69823216705591) (lf 69823216705591)) (node (lf 13355938164704931299370) (lf 990874390923231246) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3416479) (lf 1044956072177893432) (lf 3416479) (lf 3416479))) (node (node (lf 102265185853586) (lf 1144013269854748716) (lf 102265185853586) (lf 102265185853586)) (node (lf 14027399365) (lf 1022425977131155478) (lf 14027399365) (lf 14027399365)) (node (lf 2023635) (lf 6789149498030877360148) (lf 2023635) (lf 2023635)) (lf 138547525812268)) (node (node (lf 12013838499) (lf 963883575726948398) (lf 12013838499) (lf 12013838499)) (node (lf 14027432137) (lf 1022424880169648188) (lf 14027432137) (lf 14027432137)) (node (lf 1024097) (lf 122055857520662) (lf 1024097) (lf 1024097)) (lf 1008923973335646294))) (node (node (node (lf 1253509) (lf 927843783054671900) (lf 1253509) (lf 1253509)) (node (lf 9002857884217955877012) (lf 8265069188806141919290) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709957996704) (lf 8560009903114404757516) (lf 123709957996704) (lf 123709957996704)) (node (lf 3440975) (lf 990906277968871456) (lf 3440975) (lf 3440975))) (node (node (lf 12147957909) (lf 7527109338470707314718) (lf 12147957909) (lf 12147957909)) (node (lf 13624713411) (lf 1022399588180606988) (lf 13624713411) (lf 13624713411)) (node (lf 1941613) (lf 999887087736193038) (lf 1941613) (lf 1941613)) (node (lf 98965106622492) (lf 122058407870524) (lf 98965106622492) (lf 98965106622492))) (node (node (lf 10478020865789331144716) (lf 1008918473160097836) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 42336231399437) (lf 124809334964250) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980549861) (lf 8560136008302017871892) (lf 16980549861) (lf 16980549861)) (lf 138547391594542)) (node (node (lf 1368103) (lf 1008905279020384308) (lf 1368103) (lf 1368103)) (node (lf 16443482261) (lf 1022431477776384068) (lf 16443482261) (lf 16443482261)) (node (lf 3244301) (lf 747682204699901978) (lf 3244301) (lf 3244301)) (lf 1035953267681312868))) (node (node (node (lf 13624369291) (lf 1135020364117164060) (lf 13624369291) (lf 13624369291)) (node (lf 34638710399003) (lf 9371981919621785370682) (lf 34638710399003) (lf 34638710399003)) (node (lf 130307766132933) (lf 846753699920838668) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440987) (lf 999907979933827108) (lf 3440987) (lf 3440987))) (node (node (lf 963857191810515078) (lf 8486430102297896402974) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8412634141899923931268) (lf 1044959917515800588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523735119) (lf 120955809021966) (lf 8523735119) (lf 8523735119)) (node (lf 139647037456412) (lf 936856480538820676) (lf 139647037456412) (lf 139647037456412))) (node (node (lf 88521357582479) (lf 1144037459110920236) (lf 88521357582479) (lf 88521357582479)) (node (lf 130305886822541) (lf 124809335013408) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986667575) (lf 693636811892932630) (lf 7986667575) (lf 7986667575)) (lf 102263507337270)) (node (node (lf 7046897705) (lf 9371864822732938641460) (lf 7046897705) (lf 7046897705)) (node (lf 122609976533143) (lf 16846143576) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522845) (lf 84668301426714) (lf 3522845) (lf 3522845)) (lf 963857187447488540))))) (node (node (node (node (node (lf 155659) (lf 1144001175226662940) (lf 155659) (lf 155659)) (node (lf 3020251147) (lf 8486466143189543338036) (lf 3020251147) (lf 3020251147)) (node (lf 1108003719927611542) (lf 5460875833932270125068) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277089) (lf 990906277566218266) (lf 3277089) (lf 3277089))) (node (node (lf 81000833945388945089052676) (lf 1144031961552699420) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11584834533905444192282) (lf 9371873843126332932172) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8707908163813707907236) (lf 8560136003903971360780) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3514795) (lf 828753595062485030) (lf 3514795) (lf 3514795))) (node (node (lf 5972893719) (lf 9371909846634584522782) (lf 5972893719) (lf 5972893719)) (node (lf 98531217821732469624815622) (lf 1022405085873045518) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958095) (lf 5903633724897170210836) (lf 1958095) (lf 1958095)) (node (lf 86870478733342) (lf 122060556255302) (lf 86870478733342) (lf 86870478733342))) (node (node (lf 122606218076303) (lf 1144040757645852716) (lf 122606218076303) (lf 122606218076303)) (node (lf 8707854107422429315212) (lf 1022408385884373028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958521) (lf 6789122477532624715798) (lf 958521) (lf 958521)) (lf 117656804573238))) (node (node (node (lf 1597587) (lf 113254932529180) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 963882476215304246) (lf 1466419) (lf 1466419)) (node (lf 140202833862871) (lf 999880490532110348) (lf 140202833862871) (lf 140202833862871)) (node (lf 3424565) (lf 8560036935707285307424) (lf 3424565) (lf 3424565))) (node (node (lf 113260302033030) (lf 1008893184392396830) (lf 113260302033030) (lf 113260302033030)) (node (lf 33538661785629) (lf 8486466157483194499150) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257865) (lf 6789068429939049660430) (lf 15638257865) (lf 15638257865)) (node (lf 3391859) (lf 846777890921480248) (lf 3391859) (lf 3391859))) (node (node (lf 2080612379) (lf 125351036829740) (lf 2080612379) (lf 2080612379)) (node (lf 5973286983) (lf 1022431474555158548) (lf 5973286983) (lf 5973286983)) (node (lf 811091) (lf 8559982885914686996500) (lf 811091) (lf 811091)) (lf 8925921324)) (node (node (lf 10625756950164884652056) (lf 927843783054671918) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8781587041621250719886) (lf 1044959919260631078) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2089087) (lf 6936804516513626652694) (lf 2089087) (lf 2089087)) (lf 927853682484691020))) (node (node (node (lf 1237127) (lf 1144013269854748700) (lf 1237127) (lf 1237127)) (node (lf 93091568025198314593337380) (lf 1135033558256894006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288977) (lf 999883789067042828) (lf 6510288977) (lf 6510288977)) (node (lf 3227973) (lf 891800691847708704) (lf 3227973) (lf 3227973))) (node (node (lf 12013723795) (lf 7896017198347805163550) (lf 12013723795) (lf 12013723795)) (node (lf 69823216672815) (lf 9372081014206750490710) (lf 69823216672815) (lf 69823216672815)) (node (lf 1941675) (lf 693632412101591054) (lf 1941675) (lf 1941675)) (node (lf 3408255) (lf 103359999098940) (lf 3408255) (lf 3408255))) (node (node (lf 18143888236557) (lf 138546787041324) (lf 18143888236557) (lf 18143888236557)) (node (lf 5302231115) (lf 1044959918186889238) (lf 5302231115) (lf 5302231115)) (node (lf 1859795) (lf 6936804515414115024916) (lf 1859795) (lf 1859795)) (lf 9060139054)) (node (node (lf 1351717) (lf 1135030259721961518) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 138001326473276) (lf 680003) (lf 680003)) (node (lf 3416479) (lf 6125039693076896153626) (lf 3416479) (lf 3416479)) (lf 1135024762163740679))) (node (node (node (lf 1006739467) (lf 1135009369000722460) (lf 1006739467) (lf 1006739467)) (node (lf 34638307581975) (lf 8486466146488078221370) (lf 34638307581975) (lf 34638307581975)) (node (lf 811075) (lf 738667310608580620) (lf 811075) (lf 811075)) (node (lf 3260753) (lf 122060555943968) (lf 3260753) (lf 3260753))) (node (node (lf 84023517438318590189256710) (lf 9371783745845017919518) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1613893) (lf 1022418279878557708) (lf 1613893) (lf 1613893)) (node (lf 8389500973) (lf 7305658328797149446158) (lf 8389500973) (lf 8389500973)) (node (lf 113258757996572) (lf 122059078811710) (lf 113258757996572) (lf 113258757996572))) (node (node (lf 34636831121435) (lf 1026933971449659436) (lf 34636831121435) (lf 34636831121435)) (node (lf 114912724082885) (lf 1022407286104293408) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007221) (lf 1044916484390240276) (lf 2007221) (lf 2007221)) (lf 98964972421172)) (node (node (lf 88859811120682653817520134) (lf 7896044232040197341236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 134154513055892) (lf 124807858028614) (lf 134154513055892) (lf 134154513055892)) (node (lf 3326223) (lf 828746999737548826) (lf 3326223) (lf 3326223)) (lf 1135033558861054054)))) (node (node (node (node (lf 548899) (lf 102258474057756) (lf 548899) (lf 548899)) (node (lf 102266058326154) (lf 9371954894725486215220) (lf 102266058326154) (lf 102266058326154)) (node (lf 12691792317210438467608) (lf 6936615359831718608908) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260709) (lf 1044919782925336602) (lf 3260709) (lf 3260709))) (node (node (lf 1171471) (lf 1144037459110920220) (lf 1171471) (lf 1171471)) (node (lf 1126003273486450858) (lf 9371909871923351961676) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 108203214782563847118798886) (lf 122055186432012) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408231) (lf 8560118003799113007142) (lf 3408231) (lf 3408231))) (node (node (lf 3825475609) (lf 9371954882630858309662) (lf 3825475609) (lf 3825475609)) (node (lf 127008023060679) (lf 1022420479036063758) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958121) (lf 675621312126959636) (lf 1958121) (lf 1958121)) (node (lf 927828393717252126) (lf 122060556337232) (lf 927828393717252126) (lf 927828393717252126))) (node (node (lf 999887088878043286) (lf 963869282075574318) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12322920481182758551622) (lf 1022424878559035428) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 729145) (lf 7674566193072293806102) (lf 729145) (lf 729145)) (lf 138547391594550))) (node (node (node (lf 172037) (lf 126450682675228) (lf 172037) (lf 172037)) (node (lf 3959873587) (lf 963883575726948406) (lf 3959873587) (lf 3959873587)) (node (lf 140202833862815) (lf 675616914080448524) (lf 140202833862815) (lf 140202833862815)) (node (lf 3473719) (lf 828750298272432160) (lf 3473719) (lf 3473719))) (node (node (lf 2214731789) (lf 810734797835321374) (lf 2214731789) (lf 2214731789)) (node (lf 12685107381) (lf 9298167932724164952142) (lf 12685107381) (lf 12685107381)) (node (lf 892971) (lf 5682272792713718054926) (lf 892971) (lf 892971)) (node (lf 3252619) (lf 936849882932035640) (lf 3252619) (lf 3252619))) (node (node (lf 3959676955) (lf 837768490630152236) (lf 3959676955) (lf 3959676955)) (node (lf 7047028805) (lf 1022405086409916438) (lf 7047028805) (lf 7047028805)) (node (lf 2023669) (lf 720657308400746516) (lf 2023669) (lf 2023669)) (lf 113258757996588)) (node (node (lf 10805829785) (lf 1135009369000722478) (lf 10805829785) (lf 10805829785)) (node (lf 53331750412365) (lf 1022424879901212728) (lf 53331750412365) (lf 53331750412365)) (node (lf 140204511772910) (lf 999900282412793878) (lf 140204511772910) (lf 140204511772910)) (lf 1135019265344110668))) (node (node (node (lf 204817) (lf 117653515976732) (lf 204817) (lf 204817)) (node (lf 103915996995733) (lf 7896125300132025040954) (lf 103915996995733) (lf 103915996995733)) (node (lf 123710025212113) (lf 6789122472035066576908) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260743) (lf 122056528609312) (lf 3260743) (lf 3260743))) (node (node (lf 29139004497941) (lf 9371756724247253647390) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548473) (lf 9371981940512506298464) (lf 1548473) (lf 1548473)) (node (lf 1958059) (lf 6125039686479826386958) (lf 1958059) (lf 1958059)) (node (lf 3539327) (lf 882808886963765308) (lf 3539327) (lf 3539327))) (node (node (lf 33537051025421) (lf 963872580610506796) (lf 33537051025421) (lf 33537051025421)) (node (lf 13893214411) (lf 1022408385213284378) (lf 13893214411) (lf 13893214411)) (node (lf 2007157) (lf 990893083023835156) (lf 2007157) (lf 2007157)) (lf 113258757996590)) (node (node (lf 88253503491431971867082756) (lf 1144039658134208558) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14430134467) (lf 124807723647038) (lf 14430134467) (lf 14430134467)) (node (lf 3383707) (lf 7674566195271317061658) (lf 3383707) (lf 3383707)) (lf 1026943869403299936))) (node (node (node (lf 10403029131) (lf 1008918473160097820) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730988573316399126) (lf 8486511182484352008250) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1859779) (lf 990883186882166796) (lf 1859779) (lf 1859779)) (node (lf 3473751) (lf 8560036937906308562980) (lf 3473751) (lf 3473751))) (node (node (lf 118207768879251) (lf 8412634118803669221406) (lf 118207768879251) (lf 118207768879251)) (node (lf 112713432342723) (lf 1022424876948422668) (lf 112713432342723) (lf 112713432342723)) (node (lf 1941709) (lf 7305739393590442262542) (lf 1941709) (lf 1941709)) (node (lf 125353386082332) (lf 14764671038) (lf 125353386082332) (lf 125353386082332))) (node (node (lf 17044242358287) (lf 1026938369496236076) (lf 17044242358287) (lf 17044242358287)) (node (lf 112713566560397) (lf 1130506871300915232) (lf 112713566560397) (lf 112713566560397)) (node (lf 974935) (lf 1044916484390453268) (lf 974935) (lf 974935)) (lf 918833288956182580)) (node (node (lf 15436406918) (lf 9371783757939645825076) (lf 15436406918) (lf 15436406918)) (node (lf 48934106488855) (lf 124808529117264) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 7231970438291049119770) (lf 3162391) (lf 3162391)) (lf 1144052852743716988)))) (node (node (node (node (lf 1335429) (lf 123151745122332) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856059404) (lf 918836583665713206) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 190221015138330) (lf 5682263784414951669772) (lf 190221015138330) (lf 190221015138330)) (node (lf 3375405) (lf 738678303980027936) (lf 3375405) (lf 3375405))) (node (node (lf 43433863667727) (lf 1144040757645852700) (lf 43433863667727) (lf 43433863667727)) (node (lf 1126002723126591642) (lf 9371954907919625748556) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076870068535266394278) (lf 990906276626694156) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359083) (lf 936839987327385638) (lf 3359083) (lf 3359083))) (node (node (lf 10805780631) (lf 9298194927933650157598) (lf 10805780631) (lf 10805780631)) (node (lf 7896134315035445444742) (lf 124809334865934) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908945) (lf 5903651739295679725588) (lf 1908945) (lf 1908945)) (lf 1035914784774340638)) (node (node (lf 1318945) (lf 102258474139694) (lf 1318945) (lf 1318945)) (node (lf 122609573945547) (lf 1044959919126413348) (lf 122609573945547) (lf 122609573945547)) (node (lf 2089211) (lf 8560009908611962896406) (lf 2089211) (lf 2089211)) (lf 918836587491065914))) (node (node (node (lf 1220741) (lf 837768490630152220) (lf 1220741) (lf 1220741)) (node (lf 12550824099) (lf 1008923970718318646) (lf 12550824099) (lf 12550824099)) (node (lf 140202699514015) (lf 5903651734897633214476) (lf 140202699514015) (lf 140202699514015)) (node (lf 3440955) (lf 846764695037116448) (lf 3440955) (lf 3440955))) (node (node (lf 1543675923) (lf 927828389891784734) (lf 1543675923) (lf 1543675923)) (node (lf 138551150198964) (lf 9372081009808703979598) (lf 138551150198964) (lf 138551150198964)) (node (lf 811083) (lf 6936651389728249266190) (lf 811083) (lf 811083)) (node (lf 3187075) (lf 936849883469054008) (lf 3187075) (lf 3187075))) (node (node (lf 102815008776331) (lf 1008905279020367916) (lf 102815008776331) (lf 102815008776331)) (node (lf 13490512069) (lf 1022418280549646358) (lf 13490512069) (lf 13490512069)) (node (lf 2007219) (lf 999887088138846228) (lf 2007219) (lf 2007219)) (lf 125353251864620)) (node (node (lf 2617548835) (lf 1035940071326973998) (lf 2617548835) (lf 2617548835)) (node (lf 14027448525) (lf 124809469427768) (lf 14027448525) (lf 14027448525)) (node (lf 1040509) (lf 936831191234363414) (lf 1040509) (lf 1040509)) (lf 1035941173053407310))) (node (node (node (lf 79791760605869320014184452) (lf 138546787041308) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 9002857885867424759972) (lf 9298077849736501100602) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709958095056) (lf 720652912099065868) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457357) (lf 891800693055733792) (lf 3457357) (lf 3457357))) (node (node (lf 10182836931262867980292) (lf 1008893184392478750) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12617973920) (lf 9372081023002843512934) (lf 12617973920) (lf 12617973920)) (node (lf 2056363) (lf 7674566188674247294990) (lf 2056363) (lf 2056363)) (node (lf 86870478536732) (lf 990906279847919676) (lf 86870478536732) (lf 86870478536732))) (node (node (lf 33537050976269) (lf 1135009369000722476) (lf 33537050976269) (lf 33537050976269)) (node (lf 13893197963) (lf 1022425977399590938) (lf 13893197963) (lf 13893197963)) (node (lf 8389566565) (lf 846758099712180244) (lf 8389566565) (lf 8389566565)) (lf 125353251864622)) (node (node (lf 125355399856260) (lf 837768490630168628) (lf 125355399856260) (lf 125355399856260)) (node (lf 14161584277) (lf 15235530814) (lf 14161584277) (lf 14161584277)) (node (lf 3326217) (lf 8560009910810986151962) (lf 3326217) (lf 3326217)) (lf 1144037459580928096))) (node (node (node (lf 11476787339) (lf 963883575726948380) (lf 11476787339) (lf 11476787339)) (node (lf 12416622745) (lf 9298185936127558189114) (lf 12416622745) (lf 12416622745)) (node (lf 107598678076773038304280644) (lf 828739303156154380) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277145) (lf 846766895805202468) (lf 3277145) (lf 3277145))) (node (node (lf 7895918115861830975622) (lf 7896134291938117009438) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13758963909) (lf 124809334849548) (lf 13758963909) (lf 13758963909)) (node (lf 8523735143) (lf 846754799432466446) (lf 8523735143) (lf 8523735143)) (node (lf 138546786828295) (lf 127558113624126) (lf 138546786828295) (lf 138546786828295))) (node (node (lf 10551816850382935736334) (lf 1026943867054456876) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 121510062301325) (lf 1022425977802244128) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523800631) (lf 6789095455934860443670) (lf 8523800631) (lf 8523800631)) (lf 1135006071070359604)) (node (node (lf 7046766631) (lf 8412634130898297126964) (lf 7046766631) (lf 7046766631)) (node (lf 122609976631495) (lf 1044959922079203408) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293463) (lf 999902481704517658) (lf 3293463) (lf 3293463)) (lf 86865042718748)))) (node (node (node (node (lf 1204363) (lf 98959536537628) (lf 1204363) (lf 1204363)) (node (lf 61027123585039) (lf 1035930175722176566) (lf 61027123585039) (lf 61027123585039)) (node (lf 139103322218701) (lf 6936642381429482881036) (lf 139103322218701) (lf 139103322218701)) (node (lf 3440943) (lf 6936723457217891975200) (lf 3440943) (lf 3440943))) (node (node (lf 81605370723245044522893318) (lf 837756396002181150) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 68723570860085) (lf 9371981929517390020684) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274597) (lf 122060555780108) (lf 7047274597) (lf 7047274597)) (node (lf 3539307) (lf 936839987864404006) (lf 3539307) (lf 3539307))) (node (node (lf 12416458905) (lf 3624255532) (lf 12416458905) (lf 12416458905)) (node (lf 8486466157489704943750) (lf 1022405086275698708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 958515) (lf 693635710636474388) (lf 958515) (lf 958515)) (lf 1144001175831429150)) (node (node (lf 53328528777241) (lf 126450682740782) (lf 53328528777241) (lf 53328528777241)) (node (lf 113813078204559) (lf 1022425978204897318) (lf 113813078204559) (lf 113813078204559)) (node (lf 1139548161054703836) (lf 747680005676646422) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 1026922978548154426))) (node (node (node (lf 188423) (lf 1008905279020367900) (lf 188423) (lf 188423)) (node (lf 33538930286629) (lf 1135030259721961526) (lf 33538930286629) (lf 33538930286629)) (node (lf 1144037465621381278) (lf 6936669403027247153164) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211583) (lf 846764696781946912) (lf 3211583) (lf 3211583))) (node (node (lf 10134659219) (lf 1035914782559289374) (lf 10134659219) (lf 10134659219)) (node (lf 34638576082975) (lf 9298185951520720978006) (lf 34638576082975) (lf 34638576082975)) (node (lf 1958125) (lf 999881590177972238) (lf 1958125) (lf 1958125)) (node (lf 3441021) (lf 1044957171689521208) (lf 3441021) (lf 3441021))) (node (node (lf 102265185853578) (lf 102258474139692) (lf 102265185853578) (lf 102265185853578)) (node (lf 15638012101) (lf 1022431474689376278) (lf 15638012101) (lf 15638012101)) (node (lf 2023603) (lf 6936723450620822208532) (lf 2023603) (lf 2023603)) (lf 139646903238700)) (node (node (lf 11476983971) (lf 1135020364117164078) (lf 11476983971) (lf 11476983971)) (node (lf 15101206733) (lf 1022425979681292348) (lf 15101206733) (lf 15101206733)) (node (lf 211114689265760) (lf 1044917583901868054) (lf 211114689265760) (lf 211114689265760)) (lf 1026938371845161046))) (node (node (node (lf 1646725) (lf 963872580610506780) (lf 1646725) (lf 1646725)) (node (lf 9002857885867424645268) (lf 8486430117691059191866) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709823778976) (lf 6789140486433576091660) (lf 123709823778976) (lf 123709823778976)) (node (lf 3457359) (lf 999913477223612448) (lf 3457359) (lf 3457359))) (node (node (lf 810731505810817156) (lf 7600896314765679738910) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13624729795) (lf 1022401787203895308) (lf 13624729795) (lf 13624729795)) (node (lf 8389501029) (lf 8560009904213916385294) (lf 8389501029) (lf 8389501029)) (node (lf 9060139036) (lf 1044938474623008828) (lf 9060139036) (lf 9060139036))) (node (node (lf 10478020867438799912972) (lf 1135019264605519916) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 44535388872717) (lf 138003474497562) (lf 44535388872717) (lf 44535388872717)) (node (lf 2072821) (lf 936830091722735636) (lf 2072821) (lf 2072821)) (lf 138546786975751)) (node (node (lf 30239724216359) (lf 1135006070465806388) (lf 30239724216359) (lf 30239724216359)) (node (lf 16443285653) (lf 124807723810884) (lf 16443285653) (lf 16443285653)) (node (lf 3326221) (lf 747682206444732442) (lf 3326221) (lf 3326221)) (lf 1135032459349426276))) (node (node (node (lf 7453250302387237781643) (lf 1144027563506122780) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11584834534455804051498) (lf 9372080998813587701818) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 134705812644005) (lf 7674692288364302270476) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473755) (lf 999913477492047908) (lf 3473755) (lf 3473755))) (node (node (lf 1253401) (lf 9298086841542593069086) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 675618016075104270) (lf 1630279) (lf 1630279)) (node (lf 8523735087) (lf 122055320649742) (lf 8523735087) (lf 8523735087)) (node (lf 86870478651422) (lf 8560226106682844512324) (lf 86870478651422) (lf 86870478651422))) (node (node (lf 122606352326807) (lf 1035953265466703916) (lf 122606352326807) (lf 122606352326807)) (node (lf 130306960629901) (lf 138003474546720) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114783975) (lf 990876590483390486) (lf 17114783975) (lf 17114783975)) (lf 102263641554998)) (node (node (lf 1400875) (lf 7896134304032744914996) (lf 1400875) (lf 1400875)) (node (lf 135804653068439) (lf 127558583386200) (lf 135804653068439) (lf 135804653068439)) (node (lf 3522847) (lf 120956614328346) (lf 3522847) (lf 3522847)) (lf 1008893184392282140))))))
set_option maxRecDepth 524288 in
private def p25095 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12c18b431d80960c722d8c5970b6116be2cb85ae8b6b165c2da41d78072075a2d1c5950b45071623881c485cb11bc17240df806e037a052c0450149126e236849a81ef011c07b40f9808e03e207ec04701f903ee02380faa027011405340a1808a0282051c0450145022e01a808a811b00d404640f5808e03d2242c46b090912662368498892b11b424a41d5807207520edc03903b5076601c81d885fb00ec17e428f8b320a3a148c59905210a562cc8294890f11ac243448988d612222d0c5950b41167e2ca859e83db01240f64f19825e3d2478c501181c636a2807cfe504493a761318e9ca01b028403b900b80f2136a170c31b08de0b842a643d18a9a032c80443cf879e0f440154ed59daa38f42238e3e9dab11342258ed4a013134c268807f1eed401e768848b1d253d7627f80971e823d74112421589c6073410a500580960d5a801c4fb0ae616aa800c4ff09ee27427ffc3c907cd3ff66468d6302a239327fdc14502a231127fcc507069e0ea264fcd7102a2327a723ce4719aa0e347244ff79ba6364c0b78cda9feb006400d813a9fe70b0415c8792891f119427d857b091d18ce2ab84df0b39123e0f1848e8b9f173c3194f4b9e9618ca30dc6a30c350e2601a803b077e0e22792c14b1691100e28384029b9708247924dc79b8e31340a58d289acf0f14209465f8d46197a648cd67192205447284c519fe231440a58dca9fe305140a88c3e9fdf08ec2a64fed84120ae413f468d8d1a1a8c3144feb85320b5a7f4c2151fcf1a2c35a86189fcb3d7c31c4e8f83e62e9a744c50707761462735c039007639ac74784751d11125e28184968b5b10d42d64fe38a0a16ba7f0c6a30d193f7e01e809b059602725a5c4f709192cc61d88b2d8356199c35086068ba71abc2e980568fcb0ec43f2805696331a2c35a86be960b04640314b03965a2c6458283fd02c62c0a596c16902ca2cb41fe8b6296132e0c5a58b0907fa05bc5984fdd8ce617be35b85ee9fb71a4c33f4fd9823e018a353c6bd0d4e14b27ebc38d1fab0fbc3d945e98d7217a27e9c29f12a13f4649e829f12b13f3e30281ac9eb71e242dc87948bb73d6c2ed462d8d6a18b27e6c55b0d531ad4354852c8ceb1abc33a45e18d6e17827e5c2b914953dbe2bc83f11ede12327e4c6b90bb53f1e3e687cf00c53f1631a862a8bab015c2ea86768fcb174c35786648d031f8c3f28062827f15d41e284130d021a1c31d86cd050612d42d5413d827e007c09e43eb85063efc20c43e387c614d41f54fc3847208dc7bd4fc1845e04bc79684131f7f18f432186829f7b165c2bf85090b5d3eb62be8fac9ecf16547b34f7f9efe16ba336c6b50cd93eee7b0859c8cc31a1c3304f47825a3d1a7dcc6430c793ede31786938d461a4a7dac42f1e35188625e86210c713ece11782bb04fd3ec61a584109f5f3cf435d46598d8a19627b8c4651ee13eb6071826e9f570c042464f3b89d2020c79d4fa9876e0e9a7d3c34f07013e9619f80629f47127428c4fa1869a3e7e1e284109f3b175402b46318d0a18c27cdc3c507e5124e24984aa8b9f173c30b4f9989de14627cbc5990b653dfe29f828e8b4b107415885a48d371a6c25e45ad8a0a16b22d2c5990b4a168c2638f7e9f2b0f242024f938a6e152c1f246798d8a19e27c8c06103693e3e06280fc9f1b0bec1f345b38a0a16ca1e6c4ed0b410f2e1e583cd00550a5e2cc82969f170b140f18d9e881316642d8440387760eaa1abc4090a7a100a1aac35706aa00aa248c46509213e262c085ac8c4713b431141ed88da11c40f64f8786c63d9432a85270d2f173c34b84bc9f0b06c47c1c42908b91a6625e82210d321af430e4f818b3a12f435d86c50d2d0a4e2cc82929eff14dc14745cb8b961a027bec6bd0cf53dee1a983510055171e2e3867a9ef3009c09d46918d221b227bbc46f08e200aa32bc6a30cad3d8e7b183649eeb07f40fd8e708c4716642af82b10b4117362e686228c3f187c348c6b50d213dce10482209e3b3c7425e4f71860212427b7c6930d4619ba7b6c4bd0cfe1886351869a8b9316ac36585c90c4208827b5c4cf09960a3a79bcf370b553da6104822f050d3d9e20e855f0b3d3d9620883631ec719e436286549ec319e436286ba9ebf1a8c3104f5d8c421a8c36545d58d42175212fc2db0631095612a853704bd3d6e35c86029cb708c41474e578a7e152c2004e559caa395c1928e5a9cab0c9c1988e549eb300dc08e80629eaf159c12c4f558092018a7a9c0c101bd3d46060811d01bd0fde1fd83f70a993d3e025833b00c53d3623685970afe1532044c0350111183635c860c83df01240f7464b8d6e192a7a5c5cf0d7616727a4c6330c76173c2e586bb0d02104c20a851d095a1672799c34b025a3ccc2e786330cf23d1e1428f458a56105a799c5fb0caa3ccc0ad4f438b2a13c42ae85a09e8315dc16485aa9e7f0d040314f3d8d8a18ca2e3c5c70d8d3cee1d7834706c53ce6188802a9e4f13a47934f379e520a0a791c4630ab6138c7914f358b320ac42d084c7051d3cce22683629e6308c412e448388d6120a797c1c704293cb609782869e5711ac17d84889e531b1c31ac6bd0c693c9e04182189e4b08ac13f4f23839a11ea331c5e10d6e198a790c34b08293c7e25e86c71e3b1af434c4f1b8b2e16ca78cc12f05053c5e1a38301071d) (q (ReplayFast.packedGroup 6 0x20ac82a90ef8b7a20c2817c465085610bc41387f5060240ba876c11901f543ae18a858308013f3e2e98fcea1d30d1c1c750e789b20a5a795c5631e5543962768f66a1c712942818518a1c315b4417856f0ad620a441984272079437e215903c8baf08a42eb45a3856a168a86ec33f05f9207e40f85511061207e40f84f10aa620b240fc555211a207a86dc20504fd20261028808a1b312747d541b9837207aa821c54b219e410c14a4fa7876a3e9a86bc53f04ad41ce3369072a1670bec1f441c18382126a077c025003e03bc85950d581f2032606480c70a99434e03680888bcf194c2f350d1897e13341c1437186fe0dc426d50cf846e082c14a4611891607922fcc4c709b20e1223ec33f09de11f22b2c56509110eae32985f8874b0e941d5460b8c22182a2efc2eb0c82177a1bcc52f0a7a0f921b5c36b06f2136a866c10d016e0fbc07450cb8d261a7223ec47d05f9184630881e4a19302dc069408581a2001c042431787320ff418b50c780de022a862c07b0275178e033809b010e3f242f150c380ce027279cc3cf216610040798f38a18317942f980e69f4b00ec7d250bf8ade10341f850bd8ace0f2c1f350bb963211da85cc06b01352fde1988bf6a16f2f9c5d1848b17fd42d624f8acaa1670f3c20246b9866e1ae20e7c1b7039d42c601d803507051aae0f186aaa15f0e341fa50ad822e03ea855c075027542a616590a789fe16aa66ac16f19a942963138248a14707ec7ce50a185220a4c29f84cf0b5d427e1a583648bf719e42fd509d818a03da84dc22904d542662678296a12f159c2a645c989fe1722285c50b0b060c5424a5095839a156c23c509384521aa2848c5610b41415e2af85a0a0ab0ac482a90570b41423e2b686a8a11b158415a85a0a1170afc1048f2ca11307341235087869a14041c9508585121532841c35509b5173604b8347044a173425e505d854a04b482e4f6b8b623c6c29f8f6aa1031594241507f896e1042837c55909ce41ba83ec06d005541ee15782d6a06b156481a50798792101a83bc4fd1e8141d62728fbaa0e7038c18083f4a0e3045407a4fb79f6e09a2837c2a90b3941b61188290a0d708dc0f546bd8a021af21f9c57101c60f1420683f3169541a6106829287e7407c1f94fb3840a0a8c7d94223812e1404111506782c6059c6dc506581fa3e3c0638290a0c7175c35d5061845e3eb21c8c34d012e14041c8505f845e0a0282ecf490501416e1e282090d59416624e8484a0af12fc26386a2a0ab14bc29b8f6b0b5d414e0f18e90a0a3158c19b82fca09f0f941f1856305f937167b0841484b308c412c4d019b8a05a4680504d822e03d2825c22b05094126118854ca08f01dc05150458416410e10683caa08301c4044503f855e396a81ec57f0a1216d281dc2ff07e106f60de81d4a0730b6c18b452d8ce214b27f8c41f1fe140de1e483e0838307040f5503585561672819c2eb0c82015a818c4f10aba167a817c6950d4940b635b83a6a057172c296502980ea0282813c5810b6140961a38b08a0470ed420d84568d2b0d341e2868f0d2a3df4330867108320e4c0b783f4a0430fc480fc66d0cf9407608e80dea0373eec20a50198586149425a4ebf8b1e162c75f4f159e2a3aea80bc41b08bd383e6f3858d1c1d40362b184829fe313d42cf4fc180ea028a7d7c59d1ec2359a7d5c4f30ac60bec24146a1875e1a827b4c2091ed13e061588f429eff13c47b34f6f8a1a3c6a7b4c2a50b3a3ebc1414f5d8abe168a7a3c65f0cfd3cde2868f889e2b163478a4f1789ea10842cf4b4b878a3ec2584c209054a3e02581c34d08211b5606280f48d8b0824143465d8cba19b41f846bd84021a6a1d2c4cd07491ae616d831a8d6f011480646b588ca3dba359cb0316111abe1a58f468d5b0aec7e046ab858a3d72352c5791f551a8e2cb8f7e8d4313e478b469f82a63fc2343c465169516b62cb85ac814f011c053466785723da223bc46308ed034601780d0891b119424641d1806207420e7c031039d0bae01982ea810b00b40424087805a021a074c03f01d1039e01f80e681d700fc07540e5807e039206ac02f01a9026601e8098813b00f404e409b807a026a04fc03d013d079602081e483cf01040f342ed80660bb20f4c04103d1035e01780d681a700bc069430580860c12183c043060d0c0e02183028613010c18445d78d8a175a2e1c6a10b85183e350860e8c9f1a8433346478d42193a321c6af0c8d17ce35785f28bd71abc2f545ff8c8617fa2fec6430bf919c634386708d371a8c34d468b8d6a1aca313c6b50c4d192635a868a8c83190432446698c8219a2342c6410da9194e32086528c2b1a1430a45c18d721702322c6b90c89184635b86108a5b1ab4296469d8d5614b22ebc6a50a5912f634f84bc8ba31a7425e40578bae015a2e2c5d100ad00462e280108b87170c00845c18b82004231ec2c109fe04b41048f368a4b18f432186cf0b5512d6161812f050214ac14184bb0a4a12d42d586c70cf71af433d841888f3118c23c447b88c611ea7f1c5971fc5125e23684969ff30edc7fc438989de0e222d9c5970b650f362ca83cc9f13165c7c4425f8096097a7c7c0471f1d396e2cc8e5a9ea300dc7a84f53806e3d4a80ac06f011107ae02481ea83e301240f8431b80960c6a18fc04b063d0c660258318862f) (ReplayFast.packedGroup 6 0xdf6286837ca3a719f434186a91f7212e4143469586021a54352437d869e0df28e8c3b5239f0d3c1c24143804e050a849c5712125473604184e9042d472e6ac8c8302a239028e4c4e90d3538ce0ab8e409b5f0b741ac4cf39c6633cc6d751c7869a10621bec3b507510dbe1b7837d09b518ae232857b03c618aa8e2cde91c62051c63c51c382a6055461451c18696105a266c4bf099a0e028dfccf91c8205a46d94f7980463de28dec071011146ee6a78de9029631e28dcc4cf09a6136481651b780fa01bc1c251b5808e01140c951b3846e467c14b51b1a35e0cfc0ea8484892313e41808695092119c633883f4a35f075424451ad8d2612427fcc34f09de3fe48698384897b0d2c25e869b1f7219fc35751ab841208bc0f191a984d208848d3cf5f0c5d435e29790d681473f040518077052903de05f80f688f3137c2ab8478a34b13b47f1852f0b41468e2708463039a080415386970c2e3c9a7dbc1e31f6e468624f848ea33f0084012813aa0370d2c80d4f4589fe0824160869b0c7219fc7a2828698c3020c1538c60a33b0f0403150db84560a6c86d515f8ab618e431b8fe10c4e11e42c682468b9b14042e64f3988663ce27c3c34b1f0d41461e490509ecb0c8c8af42e180960b8278ac34b1ec9190e19a864281df01740774ebf9d7e3c528c5c22f2315461e08c8278a2b7011c8c35157815a455a182c32f0609086e083821aa28b07cc8a24b2982222ca22f1c0a90bc518460fb8610a17b036c85e50e3867e456a0e7c1f3039d0bbe1a882ee8d4b13e435250c389d6438a18bc339062d1a1e05490c28ae715cc34345ad8b0216b2411c66b104540e619b903884bf0cdc12f518b840a0af413f4cf382d233ca11ac235231545ae09684148d4f171c2d5462b8d4e18ac134431d86720e6418e43df867e45aa1ebc3d707be15328cdc03f020e174a840c1d52102075a805c0a5229a402a8ccc43306ad465e20d843ea32b0e748c9c1871f81190e0fe82eb8226174a002c0330c86174c00282eaa3230ddc863518f80fa01ec26d518d8ac645d28c5c23300554626283834f09de136a828c37907ca0f8c828840686c313941a58360a30f045c031426f845e09bc7e2827ea09316648245063a06a08a4831518586720c628c1c5e10bde026c00380e4a30328cc2158a3ea2ff23dc47c8435154523de2178427085623da8bec2a310c145ee27785171f4a0e028bcc503092945de180849f0d69432608090c8a2eb13ac242517380ce45ca795c4f31e5545ce0548086a2e300cc1958f9c8bb7176c043515780d6455a8b7c17f0369459603491648bbf0d7c2ef9164a17b007c00d8015004a42f2074c0e907560c1a8b6c2351ead45ae24084aaa2d3007c044516786760c6a8b2c0b106be021a318c90f0b6e24322fbc6310bed42760bc909ca2c701b4045471d8e3e1c740315161802a006c03140138026006403140859f9202128afc04305b240ca8aec2511ea101c6038807309b5456e24082fca2b3087404c5157871a026a182c2d909160c128aac41d1eb93cde2188f36a2a713ac7445151830a427210dc3ef01cd084e10984af0435185622881b483cf18540f350a38062041c01f83352145453e01180a4a29b01dc0524c1783e20084052469f8d3e305c0a48c1ea287450c0aa814915bd452e1f78b46a29301d47bb4b1381562c4a8a3c5470a6644f617383e69d1f040405b80e4972f44f47478b96a28b09140e7514396a2051c574514188420bf289fc377011544f60fd81f7170d44ee0198031171d44e689c815302922c6a89ccb23028a2d4289bc0af01662bca042c5e9010944d61299116a26701b4052513197022fcc2248bfaa25f2dd40a28b549653040c0848b41225a2ca27eec0e71fba103a896c1152259176e2ed81a4a25b02fc06f512b976a16445fc46259e7a1892894cbb1175e0d7c5735127803e022a892c47516e9448e08180e6a243010c01f8b3ca23f112c5c2511d8a76151c236846f080e10141cc8318a237446c2c5858d1765446e5dc858f17fd44465f8844917f11b7636e9110a23312ec20b511788d611c40ec5113a2262dd288ac12d1acd444e2268bdca2232de42238b7a8dbb112c2268bee8db71b6c36e8062a21f0dcc886c33d05f9442e01b910a8c83015c32082ec968b0dd41f0434997d62fec1f78b4485d31384174834906c9442e060806f1eed4426299859ea20f1a0c7dc8280a20b0d3420a44938676124a2eac5d5081d3c5e2af8f16a17f0f1485f5103846e082c147510183d6126a177c4ef077a0bbc1c150ff8a2a144426d50fd808e01140ca50fb878a1062335c66b1f2e43e2335c66b21f3438441950f788da160c413509787ce0dec1f2466b8cd620a4848c5811fc50ace27682b32121209e1e490968cd719ac3fa90e1106610bc21b882b104e0f14581867d0cda0f147de882f060242fa870d0e121eb43942db8830a0eb41d45a550f1877e106c0d8845ea1c316ec415502f85620f32335d0f121ca20c4817866b21e210ac41384f921e919ae870866b0ad23f8a870d0f121ca20c4817c5b7106519ae81790f10a0a10ac4138fbd104220bc0718301069a0f141fa866f0cd6197c7be838f16960eb47cc8824a05f127487890e5106216dc8708833205e43d67de882ea1e713bc1df85188d4b119435250f1905643c42dd8832a1e3))) (q (ReplayFast.packedGroup 6 0x1a4c3169227112a430c448881b08c6138c78e40d78b6e494c09f82bd045e035c1dd881b040a04cc79681308267035c1dd85b724a604fc439834b0ae604bc098c80501c310b414040d78b6e494c09f887301c216ec15e8571152621f436586c70c6a206c27e86f90de61bdc37a82bd045e081414d923f23920a1c796846308ca119c23481330262201444888950b8606c486186070bda46740d380d701ba2c7209fc0e124a616dc15e8571054204fc09684f712be106c7fc84b1084a10644b944f7825a0d2c2b984b1a3aa24a209fc0e10542494c2db8571027e1b1c7be8969090b0d348b5413f857a2eaa070d2530b6e12142b880e1027e0eec40d8205096210b4212921c896309ec140813d100a04bc6fb42818362117209fc2bd13f62a4a070c0e1090a04fc1df84ef0502141c1a78e892162106c7d391e905ee012c7a7922f03660b5a140d25320be0af42b88a90827f15c415e92530b6e417c54883bb0c76172c790813f07921094875845d153a06c427b901911e5038692985b70502206c2db9253050221142aa82730dea0af42b8822f2316457c31b8fb90962224431686cf110a13ac1358a93084a03841dd8e8908ba0d5c0d98f4e93f71b1c31a918b10350a0692985b70ae20a0431e8928850327ec2b885b724a60a04139855520be08bc31b8627048e071c795915f0c7a27324fdc5710b6e494c140905f0c76172c4fd8f2112bd27ee1178571057a16dc929905f0c76172c8af8a9107763c8409f87af0f5a2a64212915309521174305c1b300c50a0615e822f15060a0431d8fb90832172c3678a090c1610941dd845708363c844fd5253890a49462af83cc890b16ec24244b384be101a242c485053215c42db84b3111a492631e89c6a3a713fc4e344b38b6e12148e99249077616dc2428299057a15c4928881b025a10644b983c9084a43ac22e8985036213dc80c88aa88333ee4367863b0b960f142d584b30831494692485b7090a0a642b8820524a210942169253243b221440283c5025e4872929c2bd1f721b3c2b885ab096618ec2e5916aa4a30eec169845c827f04b409f8f21151949262db8485057a15c454891d38532462c82f881a9757492c4b44a93a49621f2548cfb90d9e16dc92444b19f721b3c31b83c509621aa2541c12d108927d61e48357080a14bc2c1825f07cd182e9258a0283a306dc30581d0890b16ec14c82b5090a153c2aa9209083a27d2242c2990b760ad48728bab13ea0af411784ed1e2e157c242881712ba04b41a582810ae7474c31d448584e6149c2dd82bd0ae208bc102918b0c7218dc31d8fb922be1a4c313862d0b961b3c123826b038e03841e2924b0ae60d2c2748f210d36222427b8485094a222a2b9ca8915062a44242849d094a2a4c27b857320320bfc8cc88ec9e4304b479049f5907e24dc78b812d231627d431d834b23a7172c20a4bab845e15c415e85bb056a43949288f171756205c4ae812d23a52eae1398571053208bc15e918b0c6e2eac3545251907e3c5c09691d313e9493e09691c0a3a7474c8e0524d862a102a8afc1cd09c6457a914c5072451417e15e812d20bd492e27e85aaa49316ac923c4ff248d38a66398e29028e3782923c4fd137d49162818498a48746747c15241894e160c281830f0929116e1df845aa47f0af491590db108948f676d8155193148ee08a80f8a13709cc84d523984123d2a8eac12d0ccd407e117812f2442475480f4f4b9e9609fa91bc2a31e963eca91ac7d90b6e1f52919c627048d42ae0c390aaa44b0b142329224a4630614832522f84ee018a916c047008a062a852d0a50d7d48ae150918a84d3078c31b862d04d141fe012813883531afc35d86a90cf241fa0d3c1a7009e06a2914c3b71f3146b606480fc8cdf46b43375119a23229c2913c57103c6123c2c682688d5708043554bab859e2eaa912c1e30b99488e2db8a40a23316dc53944b1896216aa80fd119050d3e6e07181271f36407c20951c9840a0d1c8e4461f8c3e0892286c50d086e3c6a910c2bb045e04bc8e9521fa31e050290ec2c3203212cc1f54fe79fce085290dc2b51e8548660e690950d1a092a312c22b040a073414286250495485e14e82a1126d48568c78138a42707348af508b825e422c8e991d4a4231a9456651e3869a478a241c4eb09051a5e2328696a41f127c84a520d8d7a1b02905c209050946c68d891f100c54826276859ea40f00e401b825c81ef045407b469988ca13ec0f18698a16b42d456751e9876e47a48fd52058b8e2c0a901c193031e01d4052520188ca0d3434b51ff825a0faa8fec28b09b53fe61db8ff8a3f713bc1db91ce91f345fc47c8431120545fe0b0843722fd47e667e8dbb02d239328fbc3b723eb0d3c1c15059838e157482c4c3782ae30da2ebc5710bad47ce2848494a3af475c07351f1807600e424451ef9916392c0a88d60a3db119427c834d0d35423e232908e9e5f3cbc2424a9f893e2a7a8f5c5430a8e46228f4d0d3074d19962f58664a15f12e4294827e82ef038c2be90af02ed479e0a58c58a3cb0d1c34d502589ca140481251e38a021a6a8f0c0490096126a8efc4650d79477610091cca3b707fc14b45db80d202bc0a385da8ce315e4232834d060219c42e84fef804e00a47f751d989c611da8ebc5c30be91a5e27c8696a3ab18dc20b84b70d51) (q (ReplayFast.packedGroup 6 0x4a4e2149070a51f4a3c5bb4bf797ee0cd41998bee97ef2fdc5ff529186520c9c5ff510f88d611bc887528f96d2122c5c247ed8f2a1fb40f18764a24b44945c2528d826a04dc7bb527589823d9a54cca9913dd44ee23680470f2a1fb43b2911d03c61f2c5d18b3507de2e7a3f2c46d08d649d42558061059e09e482f833b06424a0c23881f109a615240eb82d50dba0a3c3f28b8b131220745cdc2a512b12e2e9468a7f055a21a23f2d13b16da2f145e08b8b17362efc08880b3008207cc02b87e50cd20e341d98b0f21a64a12946c2a3054222628d4c97d159e29cc4e48a410ada08bc10284fb03c60ae48d44f258026022258dcf2502a2051c58d528188d611b49408982a16b11ac23690b4953f11ac2368a9f15354a2e26084c90a314a265c98ae306be2e3a7e8cfd105520a8c4f7528388d611b49415287a12e0bf2942cae9177a0d7c5e05283867e12aa792cf25163d3d867b09264968b151c299808d06ee2d121bac37505f94a0624f8986a24b44945b3527f8af240aa93ec0bf00da3dda7c3c46d08de3e1a93dc46b08e2075a338c3c50ce149e62a3853307c949de1c59012a29303148a447d78fde16f43eb52758682496a784d275089a112c78452759cc2111c72e52739126127c44b52718696468a931d2630d8d4296052818a9e0f42942ce4d059e1e34141c68f069f53141c0258045069e3ea2937c5090afe4782262c507098a0e5c28c495589ce2552205c0470096102a8d3c433031d41c605f90708d4f08c435342259f5a469c112526d869a3e7c7edcfdb1ee149ae08c9150844313ec1105269840a0a8492784e90a4e12f2933c6790a4e2c0a932c4e7055a1672830c2bb20c1498e7be9104a4c3054463e4cff82ca33fa8e0c6bb0cf247028e3c3c5238d497e19c831aa4bb15d42d5426f81c609ba7b8c5791ee109a62bd8268a09704b482549ad841226b292dc46d08d612aa28fc2a309ce081431d86c3025a167428f8284a4b3118c27083470ba13f9627591ae84430ae454881e31fca088292bc23704160a5a92acc75028e38aa929c5370799493667b8e3702d236c27b8c4f91ee148fe1e286a8a46f1414351523389ca40d2915c53f1fc51b16037802a8a4b14ac29182c10a4a1b1290ec2c30b55092e0e380cd049548060c78075032547de2b38039006e096a8bbc4f922ed102621a8408a3e715b42b88a469f3314147cc51e5893e1a92880c52b08253ebe28191009f0f0cec18c49eb88c627aa7a0c1bb041d3c76092828496630abc09e4b2d855e0a52533ca6702ed29f616088c0834306840ac4a6f965a0eca533c0d7148d297e08880b3166129567a08a1fa15226824f5c4e30d7926b615f828292ab080478e466f8412478a1fac66f07e91a562bc869491c7144c26d48658622102a353c2af0521196e3538d6687e710bc2d8417782ee29bc1f991e48bf717ec20a43f393d629541a5817714de255447183f31e6e297c4d683af0722196c7be8415024e21921f9ca6f12aa238c53383f3143d29ee1008f8693d705dc5378f170b7a29ea0bbd0e514f605dc8fb45ff824e3eba0bbc86514fa27ac8728a7b12aa238c213842b14ce04f452f83c5024e3e842a8867d0d0641d433685ff14aa106c1df8a1f135a381c162817694fb43949008a7a94eb109407b49eb93d616cc53e49eba1ca16dc53d495592aa29bc90e8a751ecd255653a921d23e6299c1e289eb088e3c5c52a886512aa408e27480831e2929d6276921c93d747cc53383c5243a16ec2b78a7d211a46942d98a1f13d60a6421b822904e6155452f8fa10cfa424c811846314e9487653d921d0b7a29ba90ec5b714fa483e2828fb4a40b0b1c1405201855a25528f9d20123e64394537520194f616b48fbc5b714f947ce2d691e58b7629f28eac3bb08b9474e18683a4a36700840128140837f06fc0f543938cbe0e4a84fc34b09d2020c1b1832b213d462e08d8f52a2d7430c56b408b8116431c1068294a0572d2c1e2902a98e3127c0f18c70a2bf41bc15481cd24661afa875d2010d753cbe27584a51e5d43a61a5869a83a307cc0e850c989c6483a47cc8f711f138ce0a88e32a163082c8d940ef80b203ba84ac5752495420e27791f6a0c7138c84a505f89da423282cc55920c540ee4e189d1060226fa813c29d054224f2811c6270d16091c82c8592a03318e45484c9f993e399a134c22f04d22a42310c2090c422a427fcc2bb1185142e27584a5061f160c281850b0a32125418783c2901308244044fed85760ae446144b98cfa1a0c3548fb909720a127eec4ef22f614627d3c4e7246d2eae14d89888ac315847f84b1d8afe40ec8f945a38ac2168a278c4f123e1121e252848695330ae44ca461f83c6187c8d04a938576407a548c22f1fd92a0e213902693f7082413f46f78b064932379c2db05f91b3e2f590c88b87141c1d34573875e43a227bc507210512c60838fdc88d3158c1f244678b0a153209fc56707c20f9417b813e883313948f242879c9a05546464281a40a492a0d3c04701e24672098c9172186244a06bd2530b6e16ec15e857101ae22348e98525026104fe06e8062826718ec2e58f20826348ac4bd40d7a4a616dc15e8571045e04fc06b83bf1062082409881331e5a20142169022826713fc2924131841213fc2db9253057a15c41178a9310fa1b2c36486c7069a) (ReplayFast.packedGroup 6 0x17bc7ce80eb01ce001c0f8809903be2e720f0c00f164a01d4588803d0c9a11142368471008e04548a8910b07da0ff45778a4517b600b4339838d0baa192c2f083090d0e078423047eb810a1934222800f164a2f8c2278bdd17be0cc40598a990fd62ebc08e8b21167602fc20783ed01f12c8654c864d088a103c2c5891517c92a663268445001e2c9401b86750c0a06b40a381ab15de19bc0b28b3b1622011c93e4a458c9a1114235846d081e162c1908a44949314ec2a380470096101a4e9c04520f92456236846f07da0fbc8b38bda8d8b046c0da466f801e2c940b1816916aa01d4588464d939e0854326866f0fc91936326866f898214cc2d08bdf0b1e0b3c5d7464d97c22f8c0078b2508462f7c3268bdd088e003c5928be117be2f8c211864d17ba0cc426884c107060d6c362846b08da12ac02d833b22162f6c5aa812d024e19bc5888663815a455c33183b28cdf003c592910b006e01b433787ed817e3dda3f2c5bb0b6e2232362cbe50b162f7a326c03708da11bc1de83b706ee10fc21c83190c9a447402380bf030a4022337cbdb0a76151c26985491676101c1f7829714c9193629d8547087e10e4308c189080d18361bb808c8be3130488445e98a8e14cc1f04075808a01d20f4c46d08de497a05cc96d01062a22042c11117bd01be238846f006a1b12007c00f0fd62eba007c00f13a602e4037815115de46445f0400f8172003c80a8aee801f17a40f4800f24f62e3c16a8b750212021410885f08bd302bc4e940b985aa2d5405c800f0bd22dd4897810901a207a611e9117171e09142f8406f80de274a048c45117c501be0f48b1100de2bbc033800f03da2e7404880410cde2f747e4802f021249ec0a88b8f22e607cc2e986050bca18340b68bce8c1b026c1d781a480df0b3c238846b03ae2e3c00785e9177a0914044806f16aa02e40a680d10212274a0f4d0d303da2e74007860d24f62e3c57781e90be30b3c5de41e984224512048c7ed17b9003e0f6802f173a01040f48b3b020224543f285c5001e18445ee400f801e2e740f48b3b0202245401780410fca171405b8a490be2193419c834117be2f6c5f2821b07de122c0b08091061249dc588400f973a07a459d8101122a00bc02087e50b8a18440078bdc8c2302cc4e9400f83d21f9459d8b9d0c261934524833906822f7c5ed8be507de1844245800f060d29265ce81e9167617c429d85490a8211b42998bdf223a0b845ed90cd04ce2f3a3f2c66f064214ec2a4854108da14cc5ef8327223a1f92337c66f17b907a60f48bce948b12ac5f2466f86622f7a0f4c4d30a9207a43378b11139e085416382cb05820b3c14788d103122f8a4e7c53b099216ba0f4c53b099207a42d7821483d32e74309860309a61524236846f17c60b541678b75177a0a3c0848153122a273c28b831703d22f924e7cbdd0166273a0f4cbdb091607a415e8176946b060c814491588d611c40f9891493c301040fb85c493a70b545ba49cf832e444c0d6491583ae2e3a3f6c0b1015a2bbc8698b108fd7163c5ef47e585c22f6a0e7c211039d19be2368471043a11860f88b9c842b11c4337846b03b208545d6846d03e211845c389cf04f60ae47e88a9888c311c4337846b03b208545d687e504c22e2448a846d0fda118410a8bad09a615248d581e3052e1fac94649cf88da11c40f8866f08d607642308215175a1f94269854917322e1c1318b35008e273c14b912d251a2c84121877a939f2a644e781cd12b1273e53c82b9139d24567e8899488c32eb410a8915058a19bc4ca8bad042a245416284710cde11ac0ec87e51fa2118248ac4710cde11ac5d681d9042a1f94467891513c222b2337d27b08da11c40f887e513a62e643f6854923ee14cc12d8bad042a099c59b80bf022a03e412b84d3207e44ec7f6866f0a2e0b4c92186dd2351274e5d6821508da11c40f882610b1e2e8a337c4d3207e28d43f28bad042a11b423881f10cde11ac5cc91ab13a6127c4e74a358a661f942a4825704b611b423881f1042a2eb41318261166a011c83880bf022a03e43f28bad042a11b423881f10cde15248fb82d324862da485a844b174527860e684608cdf2ee41308ba688c32e2413081ed170d08562358a45042a25242719299098214cc2d0908d05320ac494b89e11446418c1028fe8842b2ea410a89e1055e288c5d689a3057e236c5d487e514960b4c14c846b148a155c26f84612236145c36e8a4108ba10b42ce8a350c3319bc3604215934625241008ba9053211b4524846b148a085430c864921914a662368a4908d6127c522529788d6291415a8949039a27825d4c53309821684525846b0fca15242388ba91292075c154825713c101d601b847108de01d4060802aa52b04bc0968806a50308147a54fd1939e073449541a38c02068a5d5cbab05560a7453f4bab91320a7c4344b479fa229fc5d58a14967b2cd45a3848b16792eb63f28bad0b1e2f4a5d4cba90b1e2f128d5c2b9227705dc0f189b0a23f2e2c40e4a9f8af613ec15c91aa8fcb15243f282cf09a61304264828f0a320b5429983cd04e2151c235846d252a0f9c5a2913b07820ef48d4911f250249cc54f808317162ba288fd11f17fd44ee0f68f59009644ea94ac7e50982132428c81ed0a8e11ac236846f0a660cf488782fd07ca48a47ac83192275)))) (q (q (ReplayFast.packedGroup 6 0x496c28c40918122000204fc11703690246230910f162e0cf401d8547221e14cc1f2811b012102662dd888081230114031400f8002026404f80910002003c23040b58dc6035c36f400f8002003c8879278801f00040ef846d0716097c047803b023602d402380bf001e402205ac00108d611bc19e82fd06b6077c236838b04be14ec2a38407016a17748b98afb08a63f8c21c40b5800211b41c5825f067a077c01d80d317d62bec05a8bfa81a711b412f85470a76101c26484530fd502162298084816b02a4016803d064e02d48cd82eb05aa2cda05ac11b08d611c4031804924b6075c5cb409188da0e2c12f803b0a76151c235846f16ee0e345bc8b81067a443c0ef82fd15c20d6c01680a922e6177493c8b7b064e0244597840707de466c44184a324b62e12048cae1015200b40478047017e40240c283290121027e04c8001013e02d45bb80d308d611bc19b82fd08da1ae412f808f099213441d483fd165e07841bd8b7c83c30d6c26884c115c20e148b983db0bba1b3c58f40d396ee11b412f8399170102d6000846b08de150419e910f03be0bf41ad80b515e2178c0b08642816b11ac237833d05fa11b41db825e813f026400084c9098219342ec92830a32027c235846f067a0bf41ad85e302c20bfc01d915b067a4474235846f05fa077c88784c106ea474422981e0801f11dc29d85470802114c007409f83be0cf4047803b016a2b7c0358673013e013c04d85e50be619bc56e804720123f6405f8ae702162b6a04fc1df013e07b4572821d15d902d60ef82ff064205ec57d409f83be023c01d8adf0ce601ac04f85e50bd617cc3378add008e402405a80bf01a62b6a339c17315d90c86235846f067a0bf40ef910f098219cc8e88453064119ce88783748cdf02f410d8af48c870efc1bac37503690bae19382ea8bb311ac2378b79067a077c17e8ae106b6019c05480870bb2178404e81ed16d208745b84329865200f42a385330c860f945b5913516ce07ec8cd9071165d19361d685418002118626484c1250614621e8c427086a06d2190c53b0a8e100423b81e1869221da077c2a30b390266000809901de0c840f08b7c876b0abc89641e183be0f6c0f0432195c22c6c1ed8b7c81df0264000832101de0f6c000808f01de0f441da82d308c205340a58ae888c32b6c0a78b2287a3443c01d84c909a2151c2a4846d0096097c35c900907520f6c1fe80ca876b0004077910f16b22d6c047803b0a76132426885470a921504235846f0a660e9c5ab838d07b60ed417e8461080e0f447ea8b2a88c3106c2688001221e13241d3803b0a76151c023900908c2100407985af232d11865b0817f08750ed6000803b0a76151c2a485410a66016c03083d116c211448b740ef81de0cfc19e928a81df1304268846b08de0bf41c2837508da03bc12f803b22b619bc031911d16ba2fa45fc8b4307de19cc096879a86eb00ec2a3846b08de018402c867705f903be235846f09a2132404780ef074e0cf48fd82fc81df134c268807f007614ec23584c108da11c4237804b066e1ae480482fd070a0ed41cc80ef1e7206d2190c08f00021324268846b08da11bc0ef832104be0cdc35c83a905fa1094219837b0d0e06d2190c00106420264326800108c20dd23f5c5af08711a1e01d854700b219de09f866e86eb02341ba866f8a8e14cc17b83e50236458406f437586ea13440ef84c9011e0e9c337467389a61524596466f96ba134c2a48b2d0a76151c337812d024e101c0bf88de8cdf2fe4096812714b6237c1f7817f16851936326800083c3132426081e10a311936600846186f602321bac1df06ea2d641698bc1029a2c9c1ed8bf086eb11b41c5825f071a0c86046837b17d1077e235846f067a0dd204cc09903be1184190464b85820852230c5470a660f94047800109921344236910f0752097c2308bf3071a2faa230c00108da097c2a3853b080211dc1a484610a7613242da85bb04291186000910f154649d42698549155211841528299051e296a23bc11721391186264846b09822a9455484df0aae16743608fe11f4611da190c1df17010c268878b7c83bf026400085470a66077c88783e483bf077c0bd813d05a6134c2a4828e83bf2de40568099163e023c00084c909a2151c235846d08de14cc5bd810d03be0e2c1d383370d720bf41f683fd0862425c597821515c202dc0338b711fbe05d486041df96f22dec04c8309000214ec2a3846d04be2ddc1c681df00de03142038b2f07de2a9c0f081ed251d07862a3846b08de14cc19f928683bf2de4236800104be2ddc1c68099163e11ac2378ae102ae2df40f0914105fa106c36e928b155a2abc24e84df0aae42ec2ce4099800202640ef430996f22dec04784c909a2011c0258a49165e0e9c7eb8b7683bf0f6c268846b098211bc0f081df05f9078619f928a83bf40541c2409987b611ac237833d05fa30041df808516f9024628b8b84810b046c0bd81b4801f05e40da40018bd21934000809116e90006326846d08de2f7c000832106620c9c5ee8bdb07760c62000c64d00022f742278be280031fac5aa8085075a003c5928075162202ac5ef81970c9a1324260845d03c22cec3378001122a1462000c00f164a01d458881df0ce602642f7800101cd077e5ef864d088a103a04cc03d08da11c433986770bc2) (q (ReplayFast.packedGroup 6 0x1eb41cd87df09c20d2c39d82010ba2172c7cf448788c611943ef84870fcd0eae048838907550796160820923fd024604885bb21ca1cca048c5eb0402014c2db855f03ca13a42f986ed21ca0f3404187cd05320ac4799809083cb3c5c2af85eb09fe1b9482f83cd0ede0a641588797058208ac096852503c917ce27184630abe17ac10084ff00ba017c309905f079a0d2c36d829905621a6c37086390be5184e27184630abe17ac10084ff0c260d2c34d867f24d2417c817876a8c2713fc93845f38582372a2f5d0e50b761d4a2f4c24318e917962b38f3086bb0aa42728463039a1794791906f0d82186c1ae869a8bcb192435f906e86bb0d7410c448789d6121a2ecc0370072159c1578f30890f00e401d84868a8308a41ba44f1807200ec2798488896341bc58c8f228943155c83a44778b1e16347894461806e00ec7ff438988360e221f4c5670abe1dda1d5c5b70b761f4a1cdc0390076158c1c2c4eb09110dd62318fcc865307346304325806e00ec2978306861334cc62b814b1ba10c1e29e83e6860b139480d42d982de36520f4c54b07cd079e6e68cd51b1507968838412836f34d48f38dd281d3307c69681471a39024e1e282bb0ae2154480f40918f3e014c3d0408589be139c39b406f89ce4a02036c08318bd01a6831829b1fcd014e2ae84f080a30cdc379404f86720e6c8a783188023035c42b400b8022002c0278b3f015a434c580404f801618340088b42809b0a3c09e401181ce0044005804d22d2046c2a4846b08e214cc06f81d705a6095a026c2d50023002c034805300d201b45a480bd001645a40348b49001611ac238804f160e01ac0eb851716ce07b4184800100d22ddc16c8b85009a01440198b69251e06dc00885c10ca6184c182809303c901b6005806900020b9c235846d08e202145bc806d00de012402581d70a2e449494787dc80db0004034800b010a2de48c880c105ce14cc0364085801601a40568b07009e01d4048405396f202b48698b06809f00d4238846f13a5002e0348325001607b416a8b2f16d2099c5b8400b83da0c94042851703be07a4034804f00a60144000832905aa2dec5b4928f16ee0b641f7830701d2194400581e686530c9403482d5165d0c9604283038a2e446a0efc53b0a8e0c0c2034085810a02c40348b7905aa2ec42c78bee810b021457d806915c2000417385470a6611441f04085810a2bc40348ae103be2bec0c08ad9015a2bcc184c1e906070ce488e41df810a2bc4236846f15f60c0c0f481df063d0c0e0428af115f601a4570846d08de3e4418c911d03bf0e8457980ad15b1021604280e7a28e0002042cadd064a02145798afb015a2b640348ae103022bdc08d8614810b01a4570800105b22b74027805303be2b6428b8afd15f6021456f80bd0ce6039c2fa8647060e122c0f68ae483bf01a45708afb0236060422981b480d3014c00080af0156077c89b8ad90a2e07b457e8ae500d22bc416c848b06062b741848adf017a058c19483070756448a194c06915e20c961f78af48613465457d4303815e077c89b851715fa02ac56c81ed15ca01a4578848b061201148a4830286130004235846d00721f6c23a8ae28607077c05780ab15b207b457291370a2e2bf40348af10916000493d8ae308ea2b7c29d84c909a61524235846d15da0a5c0b38177122206242da864b1395077e5a290d30611069600082e70bd101a61cd806880db151c1f4406988da11bc8c2406585b20c0a007c3251f39000600092830002003c887928a801f01942a3853307ca003c034814702aa2fe45ae8bc922ba2ed41948591180501a60368af680cb069428b81df00da11ac23681ed00d2011c0258a490de21bbc3748b3d05fe0fbc250806515e101a60f68001034a0cf4235846f05fa01b401d838515ee01960f6800f03be0444235846f0002069419e82fd06b6151c29983e508da00b40578065223a1ae423083750b8a3f24043917300d22c5c03a8b5c80cb003c057802d0222000401d85e300ca021c7e48c03174a0cd44f043858a8e11ac2388b97027e0762194c5170349077e0d285170a8e14cc00081a5067a0f94235846f05fa0d6c0368af5001e02bc1c28fc903be00b45ff81ed08c242dc5d1832913c10e16043917300d22c5403a8b5a86532bd42368b290652094489a8bc5172a084440c41df800211b412f839917f506965fc800108d611bc260806d09a20e1417e833f0b16300a036c00f0002077c0d28309008a00ec03691691eed06962a3853307ca40542a085d90962003c12881a516ba05245e441a5896244d42a3800103be11dc5fb800f222200ec2f581a50752011c09f808c834b00040ef9135001e06940f68b970bca01148b182f71eb1179658585e5161917ae5b28b5b169a04440fd85e503da2d3a2f2c03100823f3a2f1c0470fd912c623b84b08bb345a406f4541800211dc01d854708d611bc299806100b20bf409f83e501b24074258d12b1805128e2ad921888ef4a0c0004461a5222f9c19a8bec875304440818b4086eb010c0208b9e86530444190c10f1765069601e800f000211b40b281a50c02181c2f090b90716097c1908f9d00622e4c8ab8b90864307b45cb430981662c4a17fcbff22962fb2175c84f01ae217a0f0c0bd096102462a38549202a032a007c00f00020244184846081a7) (ReplayFast.packedGroup 6 0x1cec493473f893a3e6239dc9450b661d2439f894511520b140f1874312de1cec4a98209045e3cb47e290608e8722a44a28f3712ce025c3a1875383c613ec1628209045e403c7964749886a10dc4b789670e7e1d160f1926c8e871cec4a9473f9f7a25fa39dc623130216f44bb85b3085e22a431189810b7a25dc7de897f150625bc2bc8f97128a10ac0f1849112cd1cde2a683e105ce000239ac16103c6038c0f58f8f1b3d1cce15389588e4f08e409a82908e4334bc0aa8c208e3f34a40aa8c1a8e1335546a382611a7d0c9615c83248e0b1294241470184ae08cc0f546fb847213da37ac86305462242379c26301d51bb616090a68dcb08042e846e3991e084473d46e19ece12fc2da46db8b2a140c27684da8db3157c1f346af835e014a099c12d02660a121a8c35105c90f2e1e582e48cbb401c77146178c2e19e479e86ae8c9b12b4208447b89be11ec31940e1877603822f1c2c70c9911ee58c80310066155c23d4005a28a091430785ed00090e3e2bc830109f20d341e2865d071d005600a85e28d9f0054946413f802a04fa27bc01509ed069e00a81a68d7f0054917469b802a467211ac01504691a5600a90448d23005482143cf802a0f3a343c0151f850d5600a83548d0300547bd43cb802a0f2a33bc0151eed19ce00a8f548ce300547a7402b802a00aa337c5990279196e27f86248c9b078c326400983ea0022329c94d12d20a94409465180fa0d62326cf710d224252325c0f1032519262a3853d0a8614d48d646478662297a204c5810811187e27d861e8c8713e4338400f8086003a192c22b064918962ba865a8c2b15648af45d78afa175a251c4e30945173e28385ce8af7135c2bd4069840a01a2077c4e701dd184e08b916e8a4b13fc292460b89fa4872191c4f90d2909a615c826881a30a6c068400582020012032c32300c909662b382588bbb159c82442578ace095a12ec56704b9176615f908a8baf0f147cd45cf869e47a22bdc4c72371156e2bd8fb681a3156c31240878aaa175a00bc555212500260198f64800b02dc068400386be00142ee80870006002400b400f8166003a1d1c2ad0552211a0cec04500960e8c1d2819d0879168e09289ac833b168c2dd819c8b47173c1d1819d0f52141c2ec87d106961c4c3aa82cb20061b1c7be85a3082917662c191e08b9f3ea41d145a3824e1baa0cec71f0fb201640228047036a3fd437e819d1fed15961c68d8c89e305b40ba8d8e88c314bc29a8406874701640da843f0746016400e805b08c21ed42db87d50b4640c4278873503ae1dc47e381cd1cfd13c602c804b003a011402d85a320621cd40eb87711f8e073473e838d19c51186787844d1ccd0e8e3dd804b008a341212dc33f05f612aa07dcb4b1e8e1a8207ac56704b5032608c80f501f60ffc064439ba0260e8c35b4389802a3cfa048c599046243da042c301217d018e00a860a805f00bc0168c1880bf08a41398486804f008c013814080bb243c46b82bd11c1014e00a8062807700540238b048073098c7474037894e146200bc03306be0cac8194015802a005c11391f70ace0b3c9034017802e00ec2ab84df08c6024401b80390f261d1410480530b3a3d2c35f82bf0e0a3f8c2d68569247e1e12029c039006e005c1518726807300dc00b803b0aae137c04880390ec63fcc1048f4b054a1bea01cc037002e00ec2ab84df00720a8c1028fa71e9616f415c8753241e1c0201cc037002e00ec2ab84df0072167435d8f3d15221c8201cc037002e0a9436c4037806e09c401d8053002e02443d287490efa15c42de879d0a0a3ed47de870902ee0b147db4037802a005c01d855709be014c04880370072095414c805d0f4a1d243be859d0d821a4c8d08fbd02ed017600a8039006e095414c80170076155c26f84611e9600548fb853f012201747f1876280bb00548fb853f1fc63fca01dc053002a00e401d805d07121e7a02ec39b002e005401c803b010a159439b82a30f162a4411782b90c7218dc349862d0f16024402e805f0d02489c7de87da810b02142758736810b005c15180850736082400b84eb0f16154411782b91e950e6e00a803900761d5c1c4c4eb0ac9021600b8015007200ec26e85650109014e2ec8014802f014c00b87ad0eba005439d85d90f421e3c37a803584020a848e685cf1521005e02980910fde00542b384f100be184c02980910fde00542b384f10fbe1d7401a801700723ef40f887e7093e17643d0878f0e7608840f18c71042239ba192c559053e48e2036c4d90705005600a805d04f20c941cd809100ba00d401c805f0f261cfc37d8681071209cc0e6806d0f610e2602980910711184e7de84aa802b0174048877b04f21d9c00b81eb0e8600543098fbd21221dd407c81e30c2a1dcc27591f08c2b017c239849f0956369474e8e6a864b0c947f1438987121f5a309c52f01223f8c3bd45f38be6111c2258d308be735a42268d328bd708ac1f4422184120882243c55b2111014e1928fe300a5118610482050e410fa62b7902a80a7024482f877b0e7e3c5c3d886fb00a602443f181cd09c61d8c10080350072020c1538c6104320ac430b87a50cf23c821d5c1e31ee1024604885b70e760eac24387c4875716dc04883ab0f5a0d2c1cd87df0eba13fc23083e923461bd2243c5b70122121c3ae84ff0756))) (q (q (ReplayFast.packedGroup 6 0x1dbc4c040b1969e2e0a001c0b10005191e2248646963304d458c43f3885e0fca16cc12305b11dee15c877a8f3f0aec3cf4ae380fa0502248c57909210df6215837c8213042457146db88da1b6a5aac5591e0d2d3e5ec816716c52d3616582c30ef92d1659f813c9687064c8da80c500552d0640780d710192cfe2cc9084967b166414486cf0a992cee13182611b452cde2b190b2816b02d437e4b2d9dc238440a48e6694732cb451c8d350292348a51ccb2d02a628e2596cd591c8205146fa4b2b9c2235c40a28e669653410414b4b27979605245af4b25a02a2bca591c7270d4e037a590c23303b52c7e8208292870f0e1c26c81c50d010fce1f98f1b0a7e426258dc34d15692c365868147028a3072068c0d112112c6609b823700550896162822496172c2c7244b179af2099c6ed4b05919a227415188c48073090c01c4b01960a2c04720469f8ab241d20dbc69f036d2c56278872102a605ac0b68cb69627364c0ba8cda95f72bec70181631b7d2c2e64481511abd01b6263806c811708c40454b05960a320c0a38df4960b0524582410f9616043a583cb071a4e05446244aef95de32b2119c2331ead25de340897702852786881872713c12c46106802a846708cc12a4a39829a374a05fc0bf2475272e2b785710ada28e234fcffb1a46051c61240e98d3e03a44e58c371a2d2c3661e81511a352c2e8e18c8702a23572583c145028e30a2582c15518892c0662c814f1ba52bf66c98e4d02e2374a57dc16702d6360a57bce69194205547714af395ee2bcc69a4af7a39605540a98c2495e738cc62c410f9c8a34e40ab8c5c820b043c0824af19a7231740a58dd695df054460a435586aa0e9a576cda71d4a099c74243cb913e0a7c4554143879600aa021c043008200f4673410b804241fa082c10b1a0e041469540238046050a0fdc1fb03f207f47414ae795ce3abc6db82651d2d2b9e5738dab04c23682573c26304ce3a2a56ec26304ce3a320f3c26304ce3872059c0b303cd026e83f820e80d701ac04d4adb88de3fba4c1c03f15b5079e0f38983198205d46b9464182c605ac700410f8212043a018c03108ea0cbc3204adb808200f465941fb9ce607ec75e4a938482090c6cc4a5f99da05ac65a427584ea101a0fbc1fb03ee39b24d6cd7d02d637f24d1c5b10b5e12fc1cd410b821604240808d868acb2a4c52f40b3930626b40b6816b195d02b63bd89a2815302cc05480b1015a3022054cc550152335a059c0af016602ac608410f821e040c68544f195ba2b6c651409d813a391c0ba856509e10436084810c95cb012c0d1c33700a5043608681011b21026e04d85e103452b8e08181111a252b760b4816d1a1d2b6e0b58caa95b32fd42238bfc955b150c29c833b08012a9617b80528bcf165c21e438d898213441c14065871a455c2f380649533315c0a78dd0952707dc0fe8e1c94bf389c0fa8e34948b09041228e708c93030490f45f787f2192213ac185080100e60808263007217dc13a49e1a0d200aa34fc0e902aa1a7a4e9c583080d272e0a6814f183103a662880e8935b35ec6e68169198d260e4c1817302ce05c4658498383ce05940b18cb885b3260416c8163197d26066ea82d919b9000e195800292ff08c44bf905f10cd25fe118922b0b6e21a24bbc2f3005508960f18301044925be0718d9e92cf078c672495392a608c4424853f1fc61e7443449538a7e3f8c4a982bd057220ca4a9c859129b0b044104945928a0afc15d8820928b1fd415c87f6924f0f148108fa0897710ac7b743938afa0f145494225812e14047d682250c5e12ec1c9491f837607520f0c33103c1245629b854b07c1236e26584d5074d22a626884c9074d0b660b282d8838715340e184da90c739e475982431ac51fbe09682850fdb3efc6b347eb9a3e37340a88c408ec739346b181451bfd08ee010823a8ebb1d8c3ae47e79baa113470447e3a52a239a350c44b0f8919862328501040a13a41a391c90ba218e433090db15221a844ed47df80c2037c1f247dd9c0a11346e847a984561ea23edcc95089a315a3eccdf91bf60d7c620475d8eba25623ebc14b028e34ba3e9c943057224923e6c1af02411f163da87ff025a23823dac12f024e21823d8c7b11c5e111c71647b1889a112c75b47ad880e10cc7c341c38386083c11dc01f04751ea61148a1c8f4b0f14811479782ae055469b46e39aca3b2c64781571aca3b2c73d86e30f2d1d262e3924a8e431c846298e3702ae34ba390c74902a61c823d0c44d08963c2a3cfc22f040a3cb23cec2c710451d9e2be902a8d1b32146ad81511c85017602e82c30ecd121e243868d1e451e5e122880a8f27084423a873a897b0a8425e476794820aec53947638ec61d9a3c7c033006200b4632478b8f1629cc52082b913911e2e3c589ab058e28723c5c2c1057a26723c2c77714460b2c468477d936222cc16489968ef70af47fc477785820ae415f88da8bd305442f48c628eeb38ac70b82431a5d1dce3b8844b089a3ba23b8ce4b088e3922009c01322c205023b7cd8102d2333225ec20509d212f23b5ca170452278a3b3c949057224aa3aec75d127d1d8e16082bd123d1d7616389208eaf0efc80b47559cea3a941218d548e9349846aa42338466075a3a1c42908b11cee39d8983128a035c2db85bb12a626042d289768e77) (ReplayFast.packedGroup 6 0x471c55742f380560bcc036438585f6158c8d74365893a4842125c24b139229cc2af920920be0f34210895113d20a645288c2109d2020c1a5867f0cae186c1b289ab05ce13fc10091a31e4e29b40e383848497272460c8b61157a31441e2905f0496283a5b0c9c920be306490b8c9704562d8449289c10fdf08143f74c9f8456155425c424b853a08ac2aa84b9249e2a5c210897d040a0a1431b862706ea2b2c17d8f2b04960f8a64bc63d1321322609691c6990f0f1492749c994e2446460c89c924922b42586c58b0b1a3ac24e4cc190b6e154455e89c9148208bc5864c7d81ba014a586cc5124160f1431b863b0d52172c25b90fa8f2f07548ba409b8a76026a1c0cfbd0b66222c21b8c6510f10dc627c830122ee1ad486c888886df2c343cb436b8aa241d2039c08d01120dac1b8836f09de01cc1c04c73a2fe2aec4e0896d15721544932820109ce43aa638c29916c220aa62fc5b718bd30662b58c1898df1a9c1ce4c5b89de46f2629ce5d1c0e051c64b4c27a2722db25b0c2c116c2372a610ca65169629425c8cb91218e320a3f5cf1701191f5e3f587d718a6051461047979a56313c0a58dc88d1b1a343cb8c5b02a6309a609c54b182531b6163862498cb0c044934c619bda35540a58c7c98bf0b044e344c5898a170a62ccc731a8e052c6f04c51825a29ca600c08d06fe46f2320cc010c82393a624c109021a34ca1c6c00105ce0e32609c695052d1cde106807e813714cc2a485470e6d01ee03d809a96ef2ddc67e8dbb02de37fa5bbcb77199605c465e4937926e374472581711b211e863d08c4897bf112c5ef47a18f42304a624c7a11cc5311e2dd85bd131131162548052837706ec0eb4b2d965a33421e5c3cb1c960f2c6e8817319b12c1601f803d197502ae0558b04980319046004c2987c60cf48274c15a19e0a4c10689768f0b0b143c249ad935a059c67f49ad9c0205b46664641935a19046c04c13888e397a5fac4471b1d2f7e2238dce965b37240b98e2a935b059c0b18dbc926f419c4d643cb879637f40b28cfa9207113470243cb82ce05b466440ab87960a6c15488e480d73d74055806b17ea240c596888f10a219ac1638ef4920701ac5fa8ee102462f7a1cecc13126e30520f0d0d3032102ae0358bf5183e3b82035cf5d17ea0e74055843d08720e2c353806b21a606240f08b01111e20ac163885080d705840c580bf1472223460a806a815702ac8698b01111e218421e8439031230a40f040ab983e390476d81111bea33e40b280ab035618042f0890321710e761ce8441830e40a21cec12317ea11040c28c45220610e41c58bdf1b663b241ce826703d63a4a5efcc4717be0ab44b6897d1627250c5898924988f223c4408851162620aa622cc1f0f163b22481c38b08711106220926b05ad1106220838b17ea05ac48687ff1206229c1568edb1c8236cc1f78ed10732191c76b493798260aac1568936983f307c538ca71055a0a944a84a7192f60a845384bdf95762b4451f89c716270b1c32d416b82d62c4c8fc439d9db639040888e411b6633e48df80ab17be06aa035cedb1c8204447208cf9015601aa0f0c161073a0e847758dff1dde36ec77283ef03c101ae6fa8cf900d63902620c9c9186f16dc4e34c29858220aa612ca51152e035c5144c1f911a45f440b405d80ba29cc47082c9143930662b78abc982b20fc1548816982725ec44682a7141930467a882d69807304460182a91fa5304650689e9054624da601c97b053629c25facf5d17e90dae1b5808c97fb103440a4bf5975e3c245fa82d708720ee401d495392a63d5a5facbaf17ea10f40c58bfd08710dae820836a980337540b88d9497fb0e747844bf99b86099c7504bf5975e3c245fa843905ae2fde1dc8f5897eb2ebc21c8bf5076e3c225fad0c715e62df25f9c0af015630525f8c0af0156304a5f6c53d07c12fae53489c30cce28ea5f4c867108a0a6c40d4be7a016062a5f2c94510462f9416582c70fed2f9642c82c5100d2f8e44c83a310392f86060812097bf460c300477d98ee30c41328c6c815b02b43be4bab9756211a172c33d06720b925e7c2c3179d24be156892e97bb0a8c5a04bdb85460aa441b4bd994ae035c51540118022219a53eca7d11ca2f3e16589ae94fb0b0c53e4bc98aea15dc51b4bbd9b2639641f78e6097730ef40294bb580c20f0a5d9c0c124292ebe788844b1ccd2d965b28a70975b239406b88d88d9f134c2a486cf052d2ea64ea8fcb14fd2e9e28383b720592cae64f901516552e962b585c895df2bbc66d4b758b762dd25cecc6f1a8605447124b999ac637fc0a58c8c947b2b2c53680d7147900460088898972f44642db8b6596ca2b425bac5bd16e92e4654b808312f92e3e2c18fae970f2e1c69b8c5b029637525c4c85101ae21825c3cb871a4a051c6134b8782a205146234b83947e09cc5064b818fca223a5bec5bd0b762262588c0cb24ae2c4414b40d3899213040694b7782e605d46bf4afd96ee2bf20b5cb7d02d605a467e4b7d9b7605b465e4b7796ee05ac0b18dfe96ef35fc0b38dba96eb29fc50a89d514962b5c5b8c27304d12d9606b8a3e96c7434428c46198c66137c30c4753812e1d4a5b0cf290dd92d7615f890e847708ec1ac4b5786a602925a7c77b058e1df24c0c4c309aa0e0a3b7c87f10ba035c42642d985b2)) (q (ReplayFast.packedGroup 6 0x50a101c0370172080c56389d5156e3e8433f834d078a262410089eb15aa08b48788aa0845b13a481191ed075a45aa101c0370172491c1018aa9138625cc11682c7147508b610384e921e22a32103c201069a081c29185271e3e492a103c34d16060a0433f85210d79080e05c81e5006e15d41e2924704f605843528fa1050219fc33e85cb0cae1a4c313866d09e6264c49482a707e2080c4dc83bf2186268402f89cc84070a9c3af875b0c4e020c81183ad2186273402f925906ea0ba41668203040e08b412544f39f4219fc349865f0aea0f1414082c709e624943ea8947054e277a492cfa10cfe0d341df8947148e27ac8618a428fab15d41e282811f4219fc163861b145647744a347d38faa19fa352c3c5137e25a431a87d3082219fc35287d58c3647723e9c34b0d4b43c454246998ec20b1c3c8451d85560ab449a403783ca02e434c85b7036240fc353907b098e133c0918277006e2aac4e28975069a371428e4037878a104c33f85cb0d261b0c35280370d1e24aa01bc51d0e8225241d5898700a61a6c01b46a592d61a3e2a892648a3b0d3427392650d1e147433f8b028d3302e42db869914162aac4e289750d3f139c83782010d821aec93391e28d331a644ca8a05127a0d347d084e70cfe172c361868e8d330aac2ac86991f4241d42e586c320de43c44b0469992d643c483786bb0cf22d2c54344f3860213ca347d2650a361af2329c3bf0bf118fe0f18e948c7b285415389888c6b280c15389688c33282415389728c2f0d2c10086988b13081430b91cc8a4b13a420b43eb853a0faa0f2c0b921ca0792256c12d078a327c6434417825a0d2c20b8f4487d715bc1f544178a36105a246c56f150e0fac4fe4381853a0a8449d4307817e0c1c86a41e583ca038607080b883cb02e4907838103ca29fc53483c50aea26bc5309205144107961c081e513aa2b1c55b8c89025a1a0c7dc866714950fc681d89d107e2162c24641e5825a12b455489c3069a14940f282a112e512b62ba84ad1912172c36690950dda0af44d044ad937e12b431e438181720e042db8a6b14c63e842a885cb0d8649944ac44f39ee208748434381854a16dc09684f3138a2aac280834d0aa20e045608417204a162454744178a4e148429484b9082d16262a883bf21862b142328b0909ce25d2279c2a509e63e8433f85cb0d26147c2c4856f0aa241d44b083bf2186261c18086a50b16249a2c4c2a51f42172c36186330a3e1cea279c5510faa03bc4b542c18aea1bb436386350d960b0485791c91522251a256c2a10ca50fae1e2812d193e32221c0c4630c310dc615b82d6817302e42868365110202e443c8381078a3ef4445846506e20acc42884ad107d0dc605c838106ca2204446855110f20d347de888b09f211941e2881709ce0dc4437907508fe0a640ff923686e313e423283710b161a94347895510550e061b28879110202e4430863f111615e4428822f078a3e841c0867f0cfa1a4c84785890d490d9605c836520aa0faa257cf1705fa1b6216fc2df0ca10fae05c850d01720d941f58a6514ba287482f8fbd13d205dc1e28465095b005c33e8fa087d702e41b28fbd1396417c90b84ad15722a8c23284f907d512b61e2812d08261a0c64f8fb91322199c4ee43eb9e2e25b425e8a8886cb02e431f8365159a143451f8abb155e1d144e343658c7e02e41b282ad14e231bc091896d12f2250c4928f97078a078c21b84131fb625921b2c0b90a1a02e431f85b318e60fac31f855120ea0d9433f85cb0d261b0c319926512ca25744bc873b21b21a921b2c3c506ca104c09186a687d702e4286863f0d3e15a41f58a6514ba05dc7d0830109e50fae2a883eb146e2a8c096822f069a3d241428415095e3eea1f5c5510faa0f14096859d01de12bc25687d307d51f5635d867922291a7e7f180b88c9b158c2414365878a19341b2463f9f7a02e22e0c3c50ade0c0458184f3924e19fc349858b0d490e162798384896f40fc34a85dc86cb0f142088fa1096e280434f8a308497170431f40b98496188c125905f0172218441f824b09da223c440857518e2415a125cb810173092c311824b06ca1a9c05c8abd02460f144be8ad10826172c2a886c324c90d9605c8ad112fa139c1b28abd0496283c81a86c10d763f8433c8fa11562166410a9189041613bc507897d24521274831838515951a7e2be905886cb092c31180b915a225f41568a97157a092c2118365141e0abc5c886a686cb0ab434f40b98496188c12580b918de1a9c92b836509de16dc61b8abb141a25ec1c284ff04022b2423184e30faa11fc55747d589c60734914849d1fd2418a23fc34d1eda3e821b2c24b01721a9c2db8c37157628344bd8a9509fe08041e284e906963ec481191a30cfe0eb456490e92186119456640b98496048c09a813706ca40fc26985b7186e2aec3ea847f0246108c86380b9147d0d9612589b5026e04d40918bc914e616dc61b8abb0faa28fc27f86cf058e0bcc2d58aaf06ca1b2a23fc97b05e62abc4e483650cfd0bce2cc83b72312022410582f286cb1a4c1a689eb15923cac17d8fab08fe1c141b249b5873a048c21190c7136a02e451449b59322271c58989b4817313fc1638c8d0c4a02e2514ca2913ba28fc589c559060929ce589896c94db0ac4929829094a3073410949c99576) (ReplayFast.packedGroup 6 0x30f2344caed04c609846ce468795ba2cec6d6459398ce00c46494195852214fc149820d21fa06542c980a48cc33aa46f4814f18f119666c98c33028e35fa31ec6590c7a313a32cc14902aa30f232acd0b1a7a099c6a4463d829e37222b9c57304be3052317c5832482478435744b385220a4c29f84b300d918a607383e70a6201c2313c11d04f1033e0678edc8c3331a469f81511c3d04362cc91fc8213042408646118a821e2c3ba45758aea371a2eac30d06ad164e881872700560f3c43245358a5e14d4202414b9906052c6fa43359d52353c0a68de88667184420043319bfe39340a38c8c821b043462481071a0d0cbe19983351e1a0cbc77e400fa2e2003c1988efa8b1330d40a88d14828b051461181471a4105160a88145188515d62ba8c1b028e34622bac151028a30ea01ec6750ba6103c020803d19d10cce19883328703097c2b640399a66386401c8d9084870e0434c824287d738fc1f58df287e30fc46c4457380da0e0c14786870a7e152c205456da3ea2d5c1c1433386560ccc7814327864e0cb477c4335865a0cd477f426d84da38fa2a0ca0f13ba035c4f4448f8efa051c6fe8ddf04ce35f2246d14316d9121602c827887e334340a88c2c87d7051c64043c798fe37c40a38e3c85d31cdc015423f948a34ec11f8d488503053c62a426d9aae054464042499d263b2410e8cf8848f334c71b821d1c3d08667178d4d02a231da109c3310ba9072688191b2838f3b741f78db48297052c6ac415f87ca0db41f3413386ca0fcc0f240ed888e3aea02fc1cd09c6086201bc03700be43941b2405f806e04cc02f80ed1f7a469414c90551e2e057c4ff89f313ce24d44c789db0392281a0afc15f14b626f45178b71154d057e0af8a4f129e26a41d784e90106140453d415f845604b424286831f72412c905863c8267017c01b8f170c4604cc2dd8a0a826716ec099861880bf00dc276815f00be071c3118f1720ae0a641098fbd048e0ebc4f1898d13f208844ec4247806e3c5c02f81c702be188c1098fbd081a0e3c0bb89f90eb624e2109c5bb0e6627bc3ad89fc83930ae4330415f80be057c01b81c7234a415478b81c9075a0ebc16982cf0f6209cc1f58a16839300dc0af805f038e3ef4206905507d60e3c0bb415f806e188c01b805f038e03b410985bb0392057a109c4ed20ae0a6478b85bb091a29620e4c3af0f49071e01b80ed038e415478b81c913ca27c44998203854216220e4c037038e3c5c7de905501da15bc2aa82130aaa05dc526846507d208a450c41c780be03b40e380ed00be00dc31185bb0ade0f145318655053a1a920e3c5bb1409021e6b58e6102a2326202fc0b905d200de0768037010e017c2de8a0880bf021c02f80ed006e19645018fbd142615e4094c301081a249a067ced90892390a043c05f01da021c0e386591f7a00dc561856d14760a0427c855502c214744b98573151a270c1148465069a1f0c3e381e3040618a4317867f0d3a091c124826d220a0f1c0e480cf0251080e34989eb0aea123a0e3c0370b7a2aa2043c05f01da00dc04386591f7a0f147d0867f0cfa195c336868b1fc615a42aa840d010a291c13985410b262b4c24e8fab07e1021e02f80ed0cb23ef455a857908ca00dc1e28a330aaa10341148273010e1d9c4b486890d622a1486482030b25017e076803705e603b401b84b901da017c2dd803680bf19640768ab7006e10342b78fa10cfa1a2c3138555038e164c24e8523188e017c52541c784e6292a02fc5550452017c1238ad5038e463232cc0ed0b7a00da32ad11514c515d686c8abe8ae70d1c79d84e90caa196434b8573040240ea1f8c9851e762a72076c50d01d9084e14e821281db15d41f885bb01d91d6e150875a81db0fc439980ed0c4627bc813875b1e2e27f23adc205010613a479947338b7624f22bac0ed07e215d42dd86190c463c5c09946198b7625d22bac3f10b7603b478b80ed07e215d415386230ade15542768507042604ac52c457581da0fc42dd815f8c46057c30c895881db0fc417980ed097316ec2de8ac685e716ec3ad40ed87e2311c15384b9019616ec2de8574819748a47d485990d9e46241069041210647ec7d282f30d2a0f6c09a823901da032a25cc3f1188e0a9c2dd85bd154227543e98b4a82670a9c5478a6b045608140994243854a24ba109c3c5045604b425c415fa04e1cca095c3c50aaa10342b782a71696020c811867f0cfa1a0c1d6844d0c361a2c2fe851902be127410982430b2504a6094812b23ad1d6e2de8a148e93055c76e46a5825a327a30cc3c5025a15bc64f84128a3b147430c43818d320e044f64699854e0a7415589568c7b081449145a594a22b522baca7f131208ac3f745238c7a0e8c155893c897312e46b3452196de2d4c5e3814708922bac1bb8bc289e7353c718815118f10b862c282e087e302e407082e98b4a0792166c46509f643a2140c27314750386070803684f74704919424b8afa1502116c465241900de05c920f006d080e24e8fab156500de01b81e50172080c1168ac7156e3e8455b89d5069a19fc3f881b1207e41ec26384cf131209dc4f580530d362b542548518845b08b455489c3069a1a9c0918a3b0ad610541638748845b491c0d8903f055e1a9c83d84c7099e1364106820b0e4e048c13b86250d321a6c28c8fa50ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae3448aed1b62099474840cb8b1a162c10c407987b60304571838280cf0f2429a909680ab05141844039889a112c64a81471205003e5838af0801301e4007817905ae00dc2d68009202a011c07880530f86019c15884ed0f5244b48d9802703aa015478b803880cf00dc3d48179030644b407882b7026e0a24145803d0ce22b941858b43038a19340ed403d879209d429783791ffe0bdc211400f801200dc007803d05a614d41e6403d801e00dc03c800924060b5c15880cb0f9a1754009400f801201e401b800f0f9a0d5c02585350792068c1f3400f86ae012c8c580c105ae064c90083c9240601d420282b70a0e1bdc1cf83110a7e0a2c08681ef005613ac0ed81c4801301e40bd803705ae002415891b303aa405421485ad007a003c02ac2d705620a642a0878b0a4a18442f48d48801f01e40c2817b006e0b5c00482b1007a1f340099241236607c402d800f004e13b42d68039806e0f242af86d9236244347d28038807b003c03c817b006e0b5c00482b1236613b42ca8433085216b47a980c100c22ed40a080d3231e07ac28780390f16063201cc7b10ee61d742c685bb0b1e3a8c1308766801f3c5c004c07902f60b5c80a8187030a00dc219842902c20adc00481ed037207bc0f592410a0600a433980ff001e108c1e18651021a144c7848038801f01e4004803703de490433981850f9a01e40bd8009006e0b5c15b81ef248219cc07f85830372012480a8187030a05841e48f2b13a62cf424983dd001e00e60178bf30356181c23b8e731b5a3af48518eb8805f39842c58e68801f01e40bd82d7056e00dc00481ef0b0601241e48b3d07ba06e4795818513a6124c0f6859905120f5c066850309de04341a292410ce603fc14c818702460d6c0fd85fb034205642258b051d023c040188f12801300dc03c817b202a061c0c284290012003c2118ffd09e62bbc5ce8b3b043a26842de899c801f002403c9015030a00b4007803700f2061480a802d085216b43e683c904ea14bc1f382f7246a014a016c4ef00961f34572867117722d8a007c00900f205ec16b82b7051600dc2cc9015030a003c016817b0be6112c0a887da801f002403c818502f60b5c15b828b0b32405401b800f005b077c87f836906ce0f8a007c17b005e0614082818713060fb40b080a90f621dc472a83c913a609d429783e705f6096c0ed856500723e745fa85f50de5002603c817b05ae0adc1448137026a166480a80371ea6016433b800f09de00241fd83f707ae158c1ee81db070d003e03c8f5301fe00dc0bd9015030e061421984290b5a05842118bb501523c2400781ab0c021784016858f0e663bba016ccf11d1a31e4759806722b1003e72687331c61002601b8079030a3d4c07f8059019a05ec16b82b705160a2409b8135053240540c3812307da05841ad84ef12ee07140ed84731f560bec28b80a907060d1400485fb02b205740d5802d0c02180c30286070bde191433a800f00aa29bc176840f1df9003e4c1803d001e2b9c19380eb1b81002603c817b05ae0adc144828b1ea6016409a813712ee07140ed82fb09de40547d5851707060d140c380a906b603fc066829902461ec42fd8159089611347828efd00123a7a079c41f08b5032e27685951ea603041e4806106ae101401381410a76160c8c78507063102968ea89f480f300dc079804521a601e416981af030205f435781952482029492887d4814b037c00f8357061a029203cc03700f210a47c181a7031d01e6079803701961654276807903da1ea48d38c170a06402a03cc0cb14da03cc16b8299006e434c2d680791e2e15d41b787d704c21e92065c2d7056e032c92b81ea80f300dc2d680f321a6032c5368f1709da44b48d3855f229a02942cf8021003e01e41ed80df0db646bc0308bb5095606343c5875d0f6216342dd858f0ece123c732418d85ae0a643b985251d62162c75a40cb806e03cc16b90d3008a16b415b85990d9e032c21181b7238a0cc489691a7229a029403c90ff1e121cca065c0450d9e166486984ef0196402c8a685030a220a5c1c0853f0a960cca079c03701e606bc17480f305a649440c6808d006e03cc31781af03620b4c2d684b316461c9c14884230a6e152c8dd8b990ae61f7c3574573808e2cec49244b3806e06c42d687c6831b3c5c01b80f30c5e06bc0d882d30b5a1f4c0c687d501961c9c27780370966011c0bf8bb90ae512ce01b84b3177221946308689124b3d6c3c848658fde0e72259c2910a9612ca3f7cc47054e0bca3eac1b1006e16b41218c6116ea1e2a0c6c0f305a62c7c12180370c5e06c42d6818c8fa700dc079862f035e06c416985ad16461f1e121818d96ea1a62079c03701e610a40c687c3834e3e0a079c03701e6062c3d4c0f105d307bc920867281e700dc2d680f3011a0ba414c818b225a06dc1b785750fae108c1308a6d0f4b14943ae85bb0ecd0ba65809251084503ce78b922d006e062c078805303220fe489680f305ae0adc92b86810eea0bbc1744775965214dc84b4767945a1d6c511475f8b1a35ba39bca4b0b7a2902399cb3b24462e0a317c5030c5d1ac62dd85bd13a91a964be85b712f51a663c586988a4b150478b8c2504e62874520899d0a4a250a34ec92b1292078c4c346998a822d943d4905d22311a2e345814f02ae346a345cc1d029a) (q (ReplayFast.packedGroup 6 0x98407e80b308790bb626784d7098e1adc01a82ed056a0abc838813d01660e72176c035055e04f415a87d7073a068417682bf059616f453f4373a1fe0da4211428986160a221b6c4db243e0db485e4087876e0dcc7ff8438806b116c04384d30a9200d480a829688f70a9c466409b8136465a22dc03508b6021c2cc8473811a141462d445b806a021c2cc8009011a10fc04dc4ef0a0e46f2043c09b010d0fee7258dfd028e322a1cfc39f04c609846158d75028e36121cfc3fb04ca31ac71081471bb9021e1cf8087006a42841698009006a16641cf80871fc614fc14b84c7073615fc85082990a5e415422d912d01660b3c89680cd010e00d492b81f1001210f4239847b07ee079c068844b07b6229c4648fe50b1608a4251890888f7021c896858f091e36441318e4a88e744b48e28b3b0661116e00480350b320e7c0438fe30a7e0a5c263839b0afe495c0f890a10a5e41542ba845b019201c222dc7d7001202cc167836f04c210f646b85bd11b10e7e21e8035010e0e7c867800908b60a44149853f0a9608e41068613036a101c02c802b062210fa21ec0090879116e1cf808701d2189c1cf808700ba107e2c7840f8c7a38a21fdcd8b185e051c6bd41e783ce361a1fbd2551bc50e7e16982cf073d0f0e82380b2873f00d415880870b3200241ce839f225a02cc49b839b0a26163c2c58afb1c690e7e01a82b1034200241ce8087070a1f5a08fc07d0275021e043809b8a92134c01a828f0562166404d84230a76002400082e71fc6047a0fdc63505560ab44994087801207ec0438035233e3de47fa859905d20f0c277918f005608e414784d920520e7c1f5c4ef1f7a42441898288873f10fc21e83b721060e7c2e143c38c46108a0fdc0090786462c043902903f600d488181eb1eba0684432824887bb0aac156889c87af163c76d43c3810e3044579439f87b20fda043c2d3010d0e7631885bb0b7a246a1c2c2cb058a1cda043c03505160ac414c81230b320024043912d01820ba4855813b00fa463c277842302d60e141c3d0ff1e110e16476890d162623221c0cef71dde16447594087801200d414582b10b320a248c48423059e13cc2c7808686ff05ac45d436797be1f72199c2810b1e3ab2193cf5123160b5a18cc50f0a26463a140c58d0b163a9a01cc05d1daa00e45ef844705010c2680980b285f7018413c42ed8342446462f8b5c84b7162c2c78eb483f70de47f141c599ee36c40b78dec82972f6455041058e2a11ec38c4035801204f401a82d5059e041431380e8820b00d416782d5020a165c31391a5011a4104004813d0486309c095d1890511041601a82cf05aa022400f901d011a002409e8a3906f60dfc8208089087e0ba48f5862881a3123c717405d87d62a640aa8149188500d6004803500ba03441698613029613bc14491fb076e48a4841838d020a10f42f38fbd0625041612d83d303890346004813d006a0174038c36f0b1e015202ec00905d2022404684ef00ba0b4c038859503f60f32038c00905a63e4412180710b2e060c5dd40718112023427782ec80bb0234277808900120ba416b8299056e1654038853b0be23f8c30686dd00b900d618482b709da165400482e905f61b1489680cd027a04147de8fe3212207bc297853b087648241cd80b306260f6c01a8517090604ac3e288e1114e0344464412b827a04ac70783191c5e051c63b43198b1a383c64e81471cc904ae225858b0b1e38d201ac009027a02cc095831911c2229c476803511ad0c663d880390ee6163c711821d19b10c4e841834f0d722e9a082c309056e0a6400482e905f61b1402e8009027a44b415b84ed0b2a10f4082839b016610fc0d3826c80bb002409e852500ba1f146f1430b834e108a184c0090d8a0b5a17dc0090d8a04f4044808d0fd6007c27782b70486037c03082ed16de2d4c3508bc685db01c492d911a85d31414283843e851310ec848843e8257002445d88b5115e226c09588b882974944004813d029509b62dd88e711ea1d6c456421996f62d6c0a38af483f714cc038415982b2163c3af41df8d1631620a5c4230486052a0e2c31513a5069e84183db23f5047e841843e806f278409b802a801300dc004811f04f1068e2c48d96831b2b342db8ace821f1c7c0ab8c4c806f0024167803680cf35940a88e4e806f00dc004810f00ce3d443464037821e002401b81a7031d019e0d19163006e0634087800900ce069e0788278834740540878190831b043c004912d1ea2063a087c1a3031a002401b81851ea2069c167810e834f0f247c0855f1e2e1b6479a80510a7e101a087c037034600240c6817b04f201842428137026a440c01581a71ea22bcc0c38429086a108c1c2897703d60c4c255810f038a0e742c5826c838b1fbc358826d0896091a0d3d0150319068e00482cf006e002421a8429031a05ec80a8f510e42060c7a18037031a009c0048f5104f201841e484ae831b002416a818c83431ac4620418d834200240c682cf01d1003e2c5800e8343002480e801f006e44b421990a4831b002416a818c8307060c3c5418d8fd606320cad0d3031506360c690d3006e0654046818b07f21dd20cac18d006e10a421a82b7048628e43068ed50d31063600491692039060e2dd85bd175105666a6858b1aa505166f18d49029a3a92082c1df0db9) (ReplayFast.packedGroup 6 0xc401a8151013616542f3843f08460ddc2a1856721a6236c186909701ba3c9204dc1510062026c0464151821e00c4013813720820ba40394137964e2dfa087d015006101e603c810f043a02be6528157181101e60a981550e3e0874603406d8c321c84123821d195205446074039827a431472d4031804e00d42b383cd041e04dc2cb850500622c0403680390a2a0674144406d804e42445808365051100c601a820f004e04dc16b8253023a3ef40f790910b2e159c1e6823d0882260c127842307b60d6c79583eb00f20d9472d806d0a2e0c745dc8031015e112c2c58e511c4e337c70d8c5d043a084439140af815e07dc0cf8e1918ae1e4c729419f97e2067c0aa8592815f32740aa8e64806300c42258e391c2a38ec70f8e45048e11d424581d080633b7c0fb8c811c7e39dc76780af033e00c2127c20f026e093c784802705ae110401a8253023a3ef40f78fe30a7a42442b38517063a2bdc1f0833d00a60944143858b17f23a0464c82110e510946124865d0eb1093e1078027026e0b5c220803504a604747de8fe30a7a4244282856706ca04f472d9103098e093c28c837f07c23e943de87130f121f441628734849f145c57b917507c2094419e8f58826f00d4013820f0ace0f3409b8b010d4e0dcc08e830b005a093c1988038849f0c241ce419d83160c2c8054137841e009c01a8567079a093c09b842307b601b406e8e5b00f104de220824f041e030401a80270ace0f341b9816b073a3c2491a819d1eb240dc17881c900560bb409b878a86e7009c16b419d81c20674035424f841e009c01a8567079a0b5c08e824f08462ee41b6d2350b7a16ec3f8424f841e009c16b8035023a465428885150ace0f340d0816b073a093c3248e5b037e0db419e8053246a311c2428249050e0ab416387f086db40dc070806b090a12e40258bbd05da112c5fc4331a45a0c1e5dc842286070a8415688e480f313bc060814100f200645dc42ed850e3b22128c7cf093e1f42127cb7f1796055457c420f804e00d42b383cd15e6108c07481c90e422bcc16b820f1cb617940eb8fab0902145c036420f84ee13bc2b383cd0026060c17b83bd0b2e1414036836c804f0b4c013415f80b6496a0a3c1850279009e013853b1fc6085401a82af056a0b3c18186dd172d009e169802682570fec2c783f681a3141c35b407d87fe0fe42ee4027804e01f40af80d1006a0ad409583db01ba0abc0a3804703ce18342cb81830ee6123a0a3c12b028e00d41ed80dd245a062c86981e7977226020a3c035056a165c8cb90710bce165c2a18539080e0e84359839c825713542658035056a04ac0a38047022a2ee47ee414796fe2d7c0a3819515f104ae2cb84c30bce10fc1ce83b7239e173c86986b281a3057c03e8035004e093c06882b503ce04ac01a856707aa15348c48373060e062c89984ef07b615b20f3c02702be01f409581e70b5a10dc2778505017e2f9a0f3c07d025648b401a802702be0abc15a84ef08b6434c8de818b0a22133408a8aa482570344095815f80fa00d415a815f08462dfc5af8147011a2be20afc035056a108c01a82b5055e009c128807d011a057c8e2845b0b5a10dc1b28505017e062c80585150a26314c226858d1cd1057e211815e830f143c471415fa0e2471457e83310cb2098c21e407d806a009c06882af056a057c03e90150b2e0bb42cb81e680fb009c0608035055e083c0af814100fa10d406882b508460d942cb838682bf009c01a82af01a20ad40af80c1006a40541d384c3028200640c380dd177201e21d3d01503ce0bb61b984ef00f1079e06084ef0282487c28891b682bf00d415a8027055e0344211815f030f060c5ea415f884603040a0807d070e00b63c5848e804f009c01680878b2e11ca016c02701a200b404680350ace0dec7ff80350ace10e48f59096805b009c01a82af056a40540c18762804f00d415a8027005a03442118597006a159c7f1850509de14f40af84da807b0bdc1f3402d859e00d415782b5005a060c3eb402d804e0bb401a82af056a159c2118187030a021c01684390a0e0d3c91483a7024219c2016c1850f9a00b401e8012804f0bb4068803503ce10dc15781b703ce3f8c29f853d059e14148d980270b2e03d40eb84eb09b62cdc32842ed806a0abc09e82cf00e1083e598803483fb159c29f90d481a3135c26384cf237a034426b8035055e0ad42b382ed059e083c251824f07aa07f42a6430787fe02fa0fec03509ae159c185914d031604541ff83db060d07d60fe81f503f239ba251c7d7006a128c07a853f1fc6060a251c4cf006a159c0dd81830b5e108c29e8f8c8927133c2638053188a146419e8482841f133c26b84c7231e46cc107448f96ca44643528c410b6e139c2a88c511ed112162dd873685db034426784d7098e00d415782ed086a10dc167914d0b5e14fc24280bf0c92062a242c4cf09ae131c0db80f5231e3d02176c035055e0ad4176845b83060cc2176c03505da133c26b84c7055e1922176c03503cf0abc15a81831ff9034626784d7098e46f426784d7098e00d415782b505da116c1289071090a1adc0df8fbd016610f41cf83f701a2079c22588e112162a7c45d4485899e135c2638bb288b70bb426784d7098e00d415782b5027a1f5c16786b706de16bc29f858101ea06fc7a08575003e))) (q (ReplayFast.packedGroup 6 0x26fa083d0bd055e00e43534103824e1f8a07cc127120d039e20a85cb0d9a2952072c42f08b9034e44c8875108e21a45d59295162502f681a8633119502be7d888f4813b3404731400f801e015204dc5a71699023e16482cb134101d603a8b86810f02bc669408191b20b1c460407f80fe26b46ea817319b901fe4d68e4e80eb458c03a82d880cf019c6474075a24e03f202bc1030221010626283a4802b05843c2400d811e0272005c1971629001e2bc83f480072c9451c4001834a000c006800700020164260800b036a4234004400d8006000429d84c90b5e0db2003c001000e000c00684c10a661684013800a800f0004003800d82be012c023853b0a8e11ac236840b06921efc3e0849f1809001e001801500020064003913f0019005600086f9002716f4375400d8006000402c805b09a615240138087051e004a005ca4902be012c023846b08da1ba437786f1093e0bfa001c41d0002012c023853b0992151c001840b069216d400587c8800f000402d80d28007000402d844f01a500060738007098214cc02b80150002046c2d0842317724a2a000c01500ae039c0018007098214cc2d0928b001a446c26085330b424a2c89a8f5900020ce4020405781ce000c003853b09921304299851724b616d419d80150b42010489886c50d9e060c5eb40418a76151c20084c90b6a085405c80f7069216dc55d401580060b3c00a400d800e0ddc2114001800211ac083819508962ffc57a87931729000e00184c10a66168400680070a7613242d787e50429003600380030a9200d40cf8003098214cc2d080e7023a00340038306806716f4422400380060b3c88d400da516000e003851724b6000c7c889cf021d000e26085330006168492d833b0a2e044c00384d30a921b740738033052a307c5e08bbf16a20034043819c801b0234869835b161e1ed433140038a2e11ac003800105ce009c169927b0dba222400187eb0842205c4379289039a0ad441f4003800e0b4c013851708d61b7407382cf01f2222414c849d000200cc44684df0c661b047f0861b08f2205c0e58041042e0204001800d0b1e2ec2020c201105500ce003910b006500fe0bb881905462252019c38d0845001e003851701ce0f047ac911a802b2fec2c78bb6801716dc10a4007883a001c0c0800b01ce00540bc9070802b005426884d300fe05f4838400b800e039c169800b0182462c0d880388017001c22882d30a8e14ec20284c90b6a0854269854908da11bc14a927b05aa095c5e6824305d6446c8b38348800f001c22e813701cd001e00384450992130400580e70a3200cc03a80c10a7613242a384d30a9211b4238925b0676101c1aa85af051e08543b782eb0b6e170444a403381824a2c92d80611ea614ec2a3925b0676101c0708038801701040058181000e044c222800105ce11ac238808701ce015c0f6803f03ae00cc0a8912903f24a2202bc08709a6152414a84450292132426091350a3214ec26485af042a002c222800105ce11ac92d833b03da44840198b4102a24a240e586f4806700cc08c81ad0c0e193c1d9809a8067000401980571f9e19a41d98b78801b000410c8bef00062bd2003c44508ba06040738007018201d400683b5028d003629d84c90b5e08541c682990a8e130423885330a32034c19d840706aa110c0708b3d0ede13f42db82eb10e620c41608866800f060407382cf01f249ec22e8113088a000429d84c90a8e13040c4800b03da00fc28c80d30676101c095816101c2054408c8153035a18042f780e5000e003405e8b590bbe2b7a095c5470a761324260851901a60cec20381ed007e002c07c927b022611142698549139e085414b812b02a22f94175815302c62f4a095c4d30a920a5c2db8a7d0255062626884d3002a01fc0c48a752025060620d808c80df0a8c037410f88da11bc0bf8181021e459c4548438833f49ec12b4107800211ac083419d80020b9c26884c1070621bc60f9284832b112c5e2416387de2f42072c0e502c607cc1338b8c82c72e7c10d8ba282a72ccc0f98b3482a3000401985c51f9e3f245bc8b4922ca2b820a4cb6d16a22ce40b1800105ce2db49428ae90bb62d4209bd293017d04665b381f316d101061d4804081f303e41908b7a82270004195832d17dd04460b481aa821f14ec2a387ac820f2d9c5b68ae10f262e12032c3ef00c903e6089811116d501065bd8107165d00fe020803f1669026e5d081f31725021e8a1848d15c2053c5a4407d888a10a40f2402d804e00d4018802d04620a4403e9230805b009c0168031028e021c0749071086a02fa016c031004e00d404d818520da00c404d8185004e043c07c8595026e108c1bb802d0a420d9c0a4818316e503e6087803101360614013803501f204641ff8827049a0b5a08cc031006a009c04d8185017e03e62b38a3905ae0234044811906f6007c7ff80f8821f00c404d8185008e009c0748b01022a0f6c087859503ce108a087c031013606140138b0101d20f541ed8115008e00d42b3810f09de069c21c83fd07fe0d442a6823506a62ee41c1410f804e00c404d8185160200d42b38150813700c401380350ace026c2cc90710192096204dc0270062026c0468027006a159c01890710bee425c04dc13d20e203a2018c031010e026c0878195006105461e684228137) (q (ReplayFast.packedGroup 6 0x79e541845d085e43b4215813d06110736275900d095202341678f5901d1039e02e845d032a10bc0e680e7011f0ab404740e780ba1174215842f15063ef40f381ed0a0207cc0a984eb01ce40320a9c4e50aa2167436081530d7507ce1048201113d039e254805301ce0dc20f6c8bf0b8222e20f3c8fd11be22dc451846509f612f20e6cfeb00ba11742178a83032a10ac27281cd0a9e05720e6c13d0a0a16bc29e901307ce03dc059415d82ba16720cac45d085e14142d790b1020e14bc29f853d1fca0f9c0e68519098e1a8c14b8299024606520e9c4e5085e05f405e83471b89074667a858f1a050736215842f20262a0c07b85050b5e14fc7de84e50c4e0b5c14c84ab00c23d4c14b80b303fe05f405e81a70d821aec2808152834f22e425088bc82fb10ac21788f7094223ea0aec6bb0cf2046202ec45d00ba0574214842502fa226443981a710f9072e09792630c15069e402881b09d2072c418417d82fa16dc0d341cb89fa0b2c10341a790ea21fc272881d033e20cc449881d0a0208041ae8107108d067e40390c3112e21643358be508ca06660f182010b99057602e815d10e60d2c0cc419b8dda20c20ccc885078a10442e586cd0cfe0664216887d1036170444a90c3112227ac4184199913215ac40290a91061057602e815d031316dc43a888710d2154483a82a3103905f62db815e82e7139c272881082bf201c43a8869103a04bc2a882a30609057602e815d085a16dc43a888710fe20741a58b4b0cfe170444b866b218627ac449415d80ba062408385b7015d05565ed880f053e202a09bc6330b3a156442040af90ea224c443881d0aae0e8c83a405d888a04dc02e4037a20600da02ec05d08ba10940aa80af02ba16dc4558303054e041c466415d82e6246a057c0af0b6e23fc45588f3118213a427e8207058e2362057c901123623d42a8834d09ca167436086bb0cf202bc29388c30d7a22b20aac45d084a05542db815b8ad6056c5428127220a172c36690a91371056e0ad8127220a172c3669077143d056e093834b082a172c36690a9137d055622e815b012310942918155156e2a844c4834709d2044c5c5867f012227548ef8ad682ab0a64156815f12d6022c0488231125607bc34e80a3012e333c0aa8c0c82b703f455089890226049c041867f0d06186c2fe815d019a3ffc2b385630b4a285207ec55101f213940cf40f992c23d8408940bb824e0c12047c2a5113d01c60468070810316dc040405f824e072a02ec05f027a1174221838b088a01740478243056e03e42db80bb11e6241447288cd0ad612b205dc243024e02ec0e58df30cfe1a0c7f08fb9096a29dc4ab858b20c503e612180f912362b1c50a8a7f0ade0f140898103193d03e615b824301f2023407e408f88ba110c1c58445011e16dc0ad88f31156080c472415b847a049c05d81cb0b961b342b590a9135e0a8449440bb824e072c33f867d0d06195c2fe8fb9096a29a452b8a7712ae15ac1e28083213e118c2a986a92046056c0ae819b033202ec06a86650761023e0478aa11312080c53f408f82be023c35d8679022602bc1e28906811f18cc047873b09d22a6a07ec15f0226040c2e586c301f9057e1568b9a81fb0f1c6f78c3f0c660d7c54d405d89d6454c2b1808d0952014c07382b7235e03a402e8025203a107a073d0bd01ba09dc07e8120811f15442ce405f8312057c0738107011e246c4798913120a22ac466856b01060f141538fb10cfe19f430d837500be089c8ed408f8312039c083815f08ba110c04681db02fa0b3c0e685990002069c04780d0839b2a8456a8989142a020c09381cd187105f60be856b024e072c2e586cd215226e44c9892906522732073c15f03121174221838b233e431c08381d901ce23cc48989051156233404184e1078a073478a8c4b0c8e319a073c18901cd072e20a8d6706962a32073c1cb233e07647bc845d088640a40e882cf1f1e15ac073808f8a26023c0cbc25b161a3bca073c001059e048c2cc85071d1204340cb83452002039a0e8caa115aa262450a89d50696073404191a31816087c63141cba33e07640be82d71ea2023c39041ad878a359c32d867d1326273412589a083570a041998ede82fb05f4550415f8312057c0d581ad020e0a642db80f981f223d20d6c107011a03a402e858f081e0bec7ac41ab82be048c08385b7034b23d429181958aa20c120c4c59908ba110c0d2919f1ef206220afc45d032a0694083815e834f02cc1e580f70b1e0dba0d2c0010b321174221850709d6430c8a985630912034425481a5037a247c87384da834b158c2cc90bd0462074c1708354832b041c22e84430b32467c7bc81890329067e2ce86bb033b19e408941978002129c18c805317c200aa0cac45d02bf16dc29185510226172c361815e8313000428384eb2186454c2b191af01a2459c85e835483034074061829082fb2b544c48329142905ce15688ac82c70ab4155893082bf18cc932873a82a70d1c27284190d2e118c48840f981f215642ab8a1082a315642ab89f68293148c07cd07501f20c120a3ca6715ad04de7c180e0825710ac213886b1f4221b208cc1271ace441420a834b1501044e0938d67220a10541a58a87084a2a3a088c67d0c5a47cc1e285c102ee291c117922101c60aec2c3826a821f2aa4530918120b6) (ReplayFast.packedGroup 6 0x109443e887310ae10a440282c909fa206c07c866a80e301042db805f8852109443f880710b201c4335811117ca207444980970402187c44b40418082017c439888506960f147d8867f0b963f8417386a7103621142748f231122430c44a866b20021194372405f8b6e0106443889910ea154483a86a717c5003e22e805707b20f4c1ed800b008210a4335800f0002048c2cc805f05ea430c58c846680bf017c2db84ff110a31b442b400f855e003a02fc0af11310106091805707b20f4c0058041084a01e43358be50222097c203856900bd01e60008599020d017e02f84ff0b561b1c7be85b7220a21f202fc89902e6017a038c89910ea21fc40e8173033d01061ec83d30081017e43a8859103a185c44b4043898e133c28c400b80860394005400f826a179401b81c900a9002e021800b001b109c22e400b88ba002c0218057027a10ac81c83d907a60f6c05e8505011a03a415b800f0b5d002e02f8057008610ac81c83d907a60f6c2d38445017a42c4282808d01ea002c85082cf00e1002e85881f120723e3c7e0800b122e24142e088fe801716fc36885e1026202a4390800b011e021c0fd8079012a003202fc04300ae017c09e842b20720f641e983db017a039c07482b71fc6003e29f800f07be03ba05ec57f0a1207047a6406d8a0a15fc7a6906b0935017e000804321623ef4215805707b20f6c2cb82e70a0a3f8c073853f01ea07c408c805f026e01b40828149019201c2036c42b1f7a04dc02f8fe30a7e141428c9013098e1374275806d052e02f416781230aa2032c36081d31fc223bc8ec88a0829304dc02f90b103e20f4c1ed833f020a2c4417a84aa820b464c082806c826f07b445b4119800242c40f883d907b604640648f8f00e104660849193023204c608282cf0196068c648817503a10466390808f05560ab403c891c82130f0c14b410580023de4328847d0219010e021845c81ff017c23d88aa80bf00241ee405585ea075a021c04300be015c02a809107b602340748299011603f647a891b0aa2040c182408b8b6e2eb2040c8f512360dac48340558086024402f805707b60f4c1ec8055084a04440458081011a1f5a07cc4e9040d022e47a891b115a24042a888c312320d1c272822d24c90156045808d01d2015414c80f908860b9c07f85b71156236446689130452163c24340f991ea246c2a881488087000486380911ef2467c09e866f00ae0f641e983db0246017c22280f500820fb421281110ca23f0412f80a901f203f40f88299168a010c1ff81090232437417e81d9020a0bec04091ef161632447ba821282330a2c3cb81138002061a07ec0810e4103e60d2891a80833de4089844301fe010207ac2af00ba179413b81d705f2014a048c4450852038202fc45d00ae017c0b0813d01220f6c046816101361f5a077c2cf01e90246173816101f20f6c09e819d0d7602343eb80150eba26c42a880ee80bf015c048805f084a056c07e4111a482430c2c182fd00a200a47d7405f87b20f4c1ed80fd02c2110c2b580ff00a20104045812700be171c8548a55138616a40d640ff8002166427590c301a21ae42c285c30a9a136411b86fa81fb0b9c07ccaa101fe13a44c440419ef243748148040812303e42db809081170abc04580e88123058404880fc81f3015c1e983db0b6e058408886a701f104460b084430a0e467c7bc811102270cdc18d90c300a104460b0811101f315440a480f88223000415785dd0bca07ac2c290e30931041e06483ff167e0b5a07fcaa11312044c1a580831ec5023e0b090c720520fc4390800b02ea021a02ec2af04b1015e02e845d011e03fc215887d150622147d086831f7210bc402885710361e7c02b886681ff023c02e845d085e2a0c07f87fd0ff22d2c1a5867f0d261174217842b0ff62a0c3fe87f70fe61fd41d589eb1006430c40040ff811e017422e842f01fe04ac34185cb1f721b0c42588111f6641bc42d8107107103fe047805d1f7a11742158a8301fe043e2a8810f0aa200fc427885f1f4e205201fc55120ea170401f410f90ee21341c9885c81ff13941a5845d085610bc5418fe32162041c297853d1fca0f9c07b90130166048c7a8841505ae172c14c86c3026d023e02e845d011e03fc21788f308562a0c08c86831f72015c515895f0f3e295a07fc08f00ba1174215842f150603fc48288ff1f420d2c33f869308ba10bc21588ff1506241446c88ab11820eac4f58130800f14ac00340ff80ba023c22e842b1506111402b8fbd0232049c087868302223ee45f5405780021174215842f0a0a2a0c2cb85a7088a16bc7de90b1020e14bc29e80e703e207541f3878f01ee404c05989830b7e02a47bc8f511ea603043698685005603fc3048319065e174c2b281f514be015c0b68da8811f023c02e845d085610bc541815102ba3ef40a9415d91ba234c45a822f057241720a9c17d02a6058c0ae417d855a0a944a54163827a025c809812702c60b3c6624163812e049c664858f198505764db85c11365054e5128a4d01262a020a8c45d085610bc2828a830b2e16bc7de90b1020e14bc29e8fe502a2058c1f3901302a623ac47485c111e1054e00080f701663de4060802b231e13740ae40e7800214142cb8c00811f017422e842f1506065409e80e7039a3ef40f3808f02fa069c28081f302a5)))) (q (q (ReplayFast.packedGroup 6 0x62614f82a3123905f609783c502f9061e2c68cee82fb088c1a6867b0c3905d62de89aa82e7011c8024163886a02e20afc2c512dd055682f80348147055404a90e51519025604a8a4f01460a9443640a393660254527815f0b6e2a3c0aa8a27045e23ac15d816304fe18dc31686390d26028c2a88571244e2a2c86f8a8123c6149c2ec4163812a293c102895a8147139c4ad40958b6e2a3c0aa815f11d63f8c25d8fbd0a7e2a041a680a310da049c6e2809481472a2c5408a2711d60abc0f780a31366025c162896682bf0554222859b01c221b20aec2a51e92081428f82850b9644020aac155151a16f4544415b8456081478e4155951205544369055149e289c4ad82a120be3ef44f98a8b04e609a44d941558b762a3a0a8c2bf059621a203ad05502a23ef40bb81511f7a439444580a911060f140a48855101201d4356880282a708242bc81e304dd0546232905f09da415478b905705320524054815102a6213c5b8883c82a711940a98835109615542f5415384d22a44139863b02aa20e20a8c849106e216c42f82290aaa0fa2054d0550b023cdc1e480a880eb14347de85ad00ea054478b886d10e21d1442541519e2e21aa03ac5ad1f7a1434104834b02a213a40a9887b10ee01d40aac5cb1695054e2d68fbd0412054c44191a523da213c14c901882a73ef45a580fb0d063ee48d2885505322a420a8cbfd1026206440a83af071d052687c8119829220ac08c8829081a20842be8823045e207c1e281511e2e20948158b4b08c6119433e882d105e19b42528b1c82a30524877882a823319ac0a4882b1e6e16041e490ef015314142cb855f1e2e417c27680a915b608ec08c414982a220a40a487f51046207c1c9882082a343d45418832829343849078832826f16ec4d8413182620b54098808d001205ec836817f0122417c0a48c1f02a204dc0a9840d02aa30f413e85bd030616b45344155829e108c6f4415398ee053c6f341518122307c2c785bd02a6310c64581511861054e0a784231c15054613e826314410526098800920be02340bd809108460f5c330413798ea053c6f1413583721c02098c02d0123002403e82b30121040e298854307c9034e20d834f0a0e3ea4879917b03661d5a068c15517d1033694a810310d102b6020894d109100560568777002a239a053d07121da3d5a04ecc4522a502564ad906f13e5023e2b8909a810f3cbc44b407588ca13ec2e8400b883a002a02bc1c71da5002e005844f0b66015a036c09d0b1e33ca02fc2cf051d015e03680571132002c20d8873077621f442b881b09d213f44188041040d015e20d806d0016015c02f80750b6e023c43a84e510b221a44238325106501d602b806d0311017e02b806d0016113c2db813d100e21a4097808701a5015e036800b089e0eb402f80570b6e21d444383c10776154483a829905ae00ec901405f80da002c1d6807500af0f2402f85b710ea2164423827304521394423881d00ae2f8c30a86c116aa224c32b80cd0ac644f41b0407587760eb42db8875100e21fc4438b4b0cfe197c1c8866a80db106c0058445012a01b405380750016113c052813d175a2f3c70040a5824e04b4472406d8016111404a8075014e29fc00583ad123601b455b812d0149000600080d08257000418941198002070a018c0010061044600081fc805b0004016410d80020432039c00100e5043e00084b6820f000490a41058002268a064c001019103f6000839a81f300048de40f5800213da077c001231d039e000900a81cb00048c440cb800243fa05ec001104d02be00086b6815300042a640a780ea002c05480a70776056c02f88d9119a23cc22782730c1a22ac153808318f60b3c64240a980be0022053c07500160eb448d812707762adc052d1050cfe197c1c889d480eb106c005844500ea02560708009011f1a6c03cc0f101ba09dc3e640758b6e01d403c8103027a002c22783c11c1a021c2c78deb0c4e00ec05240879c1a162c2c78e131bd609dc1c4407580f201d447382a501f901d6005844f00f204f40818e0d00ea0f042c78f591bd501e6005806d0b6e0eb403c88f509ca0d2c02f88cf24661b0432b8363010622b203cc3ad024e017c03c8a87220a19fc32f8391137501e62a881270a460c1202fc3c100be01c613b869a80db0eec005405f98fa0172005c41b0015015e40e906f108d00fe2db8806802f0f2c0538936801f049c209400d83521672005c00f001a015c007800b002e1174217803f110a219c402812f1ace1a0c7dc881b0f3e215a01fc42b20720f641e9842b085e02f401f886d021e1ff201fc42b085e15442b783c5007e04ac42d87f92442212a01fc10f007e1fea00bc05707b20f4c1ed800f00161174217842b207201b400b888510fa201442b8895078a01c47d0401788ba10ac81c806d085e005c02f886d09ca220c232884f0ffa205433582c50331017e02f845c80e319f42b7907280bf10bc215801700be1704438405f885e10ac00b90b101ea15442e0907510320aa4421401790d621dc426887b16960f14232867d2162005c07a883a801f002c007805f08ba109421480710b6e219c43e88050ad6072a038c15f1131017e007800b00be15ac0c48873110a219c1e28fb10b961b340cd405f83122262020c2bd0f39003e02b800b001e1174020805f00e2) (q (ReplayFast.packedGroup 6 0x1f40a189a920be26bc2a8892120ea0ab40a4415180fa050c4d48561135e16dc4d883bf09de165c2828f991f6a127445980af06fa3ef44d3832302ed01f64c5815500fa22cc0ae89a7028626a41e28149024e034c4d2827b02a1057603e814313520e2c2218fbd0b8205da03ec07d0291055687289af0b6616dc4d84143828626bc0ae89b10b0205544d584270dc105560ae89b1028626bc222815502bd000621a813d000105562c081550b61057e0ae8119136105760ae85bb135505760a18151a1ca26ba0a1c5bd0b6e26ac54189b08283002c22f413f90e601d443a403f827e00fc402413f8272201c87285bb033100fe01f81398b6604e4215819900ea16f4402413980ea20142de819915061ff43fd8fe30afe1704401400f801e0542031c00f00c503d600780f4813b003c04e4071801e01c2005c00f001500de00780368257003c2494129801e1aba087c00f021d04260078c1281c3003c62240c9801e2fda035c00f00d502d60078bb8812b003c0a14089801e04fa02dc00f0d350166007838880a7003c34a404b801e1a42024c00f1f49011e00783ce808b003c3404031801e3d62015c00f00550076007805280373bc42248eec803303bc09d401381f204aa007c0890032016406480b5003a012c022804700b61d943e5871d001e100c3dd8097197e038c3ca400f803a02540098765016a003c024804508a20b4c12482ad0e81006606480b5012a006c00c8045008e00c40b984510395032605a81b1012902d600e800f0b360db204ac0b50026006400d8095027600b48da40b5812a004c00c801b0276003c2cd8445012205cc0704095803a0164022804700b648b404480b30e3902262db800e80630074007805900b616dc38e401d811216cc937800f002601640238031004e06d41e8817b0a1a007405a8095025205dc3cd926d0f3102560098049008e0a94117812d162e4172044c5b3001e004c2178089012a1c2c096815d0dfd025600c801b0b6610bc09d8045008e02cc2d984510032006c217813b008a011c5bb40898032006c2d9842f027610ac213850524de003c2cd8047019216bc29f8109052e022404a845108a617e2064c7070e2e1c4438787450e05020e1b28198801f032431180c90ec20124023800f24de3f8c0e987910b021f2400e815f0e3500767cb8013008e0024353842f02f600c2007c73d002603243b0804b003a1fc427f800f00121a9c0918791058e020c0e98b8f0c4a1f22041c2011749003e3f880c90ec21c6c165856b09fe1cf4009804b009200743c88083248a07645c78faf093a1f840eb87c90a7e038c92e86cb0d921b1c7f0862d1efa418c3bc82af04ae09c4135852b001d020e3c8871b0e7a004c00c80890ec2012402280470fd2074c35587b91f521ebc0418c0d185605bc7fa8c3a8193032439e801b0032050406481390ec21e8c009922d21fa06c401381311f521e440f687b9057207443f841398ec2004c00c87a30542082400d804502721c6c09282bf0b4618e430d81e70f5e3ea43dc8097198d079e8e680128193417c00980c90e46079c39587290e4a49bc14e827304d21ce2064d05f00b209e4009801b0032002409c80df003a011402381d503e60a840fa87470e0e1da415f80c90ea907d6009905f0032022402c82790036002409c80df09da07d47b381b483eb004c0248047073e0dba0f9c05904f2004c00d8019001204e402280470e161d2c3bf876d058a09cc0e041e78e82079c39441ed8f22035c3d141e781ae1caa0cdcee71b7a0fbc77840b5a4de143405a4095a4de025438787170e061bfc386871109f2119410084e908fd025693780950fd21ee43e481d30921025693781ed0f56025439687a703ce1d34273819a83db13940f981f503da1d3c3d982cd0cfe2d2a0f6c46509ca13e423f81ed244a1e1a0fac045008e1edc3e0878d0eb2038c280809715fe11fa0f9c1f503e61ce4100875883eb1d3c100872e83e707b410085c10e6107b62e0875083b3012c02481d883cf028c38680e30f010766252924483a71d843f481e30f2107463b0804b009249bc84887e90f921e44180863e839b0804166412982ee1dfc0f1874a816b272c3c387830f1a04a43c44013839a004c37c80750169073600986230df1072e09d8b768027004c2db86fc802749bc37886df0292078c28290910dd2004c7da84bb0dae124437340518ac601420e3c92d0546277a0a8c451001502a604d801480030004054843e81930b4c05940018abe0f34169859509da00042af843120be00d40d68623038e02cc0648035079605240a887730a2e096a0e3c199086200d42dd880683870b0c15f89ba8383378c6d4816f19d906b603a888f0c462e22083c10d020d03d62ca84ed01e906a601a85b2833306b448787ff035207040cc88e083833e5c1578034835306b448788d70ffe229c0d485050e2606644708f970d4642448328035005a06fc7c886bf01d506660d6890f11ae1ffc45381a91f7a06620d6c5a7073a06b431188e0835b06b42d3839c835b3c5c45388ed09d21ffc1508417117506a615382ad1192417c48641a7818a41320d2c52f17d90016108800483470f24614419f85b60c5a07cc4ef0a0e03e20cec8571132221443e85e31129066e1008642833322ec110890a811f038c04740d1848603420cac5bd1321) (ReplayFast.packedGroup 6 0x26c11789fb0c723d7c06d809f03ba06e47b9808b09fe0bcc50740db9f7a07bc04fc09f01d5026e04d8fbd03de414c0bb409b81b6022c0dc809a81b727a44f685b913dd026e0758e91022e42b40f1801d248205da025c025002a016401c82d305aa036c07e813500963d5c12a853f0136367c0f18177092e129459040fd848227a42de89ec81b700e404f802501b6082400a80fd03ba07bc7de8b470aee172207ec0150159036e00a82d305aa04d402580ad8136163c6dc409b84ca163c74c402580b2036c06f80ad013609040128142815b00e406982730159037e2af805681b704f406d409b80720b4c16a809a81b7005416a82d3028a052204dcf570a7e3f8c0d040258312264a00ac2d505a600e404d8025002a017406d82c9058a188c06f8f6b006a052206fc99513aa0aa449540db85aa026c16980150c46017401280ff007d005616a82d30136009400a80c701570b4c16a8fe3234a14fc7ab80aa818f0b1415d8142804b031c01280ea818f07ac0f791031f7a00565a78014804b059c856904d004a007c06381eb01420a447428ceb043a050c848877a81a70b4c16a804b010203aa04dc26300b20b4c16a809b0482034c54981b901d5034e01c809e813700e416a809b00ba188c05682c5033216f446640ad832a264a04dc2d305aa02b415c877b0576026c45740ad85a60b540a182c5058e2314473809ba4563d5a02cc0df00b2059c16980d3209a031c148801f015a0b5404d870904c2346c13e80a101b6050a06fc05902ce0b4c069904d018e0a4416a804b015a026c3848d191a7a09f40a182c504e62312069c2d5013602b402c817f01a5036e130821d194d034e6a282611aa1030e08885671ffe2b9472b40ad80b200e43098d648137016401c82d305aa030c056809a8187045c0da8135001102b602c816701530b4c0df829303de02b40a48fbd00e70ae4434405980b2344c02c82d50152098c6a6405985aa01cc05480db01a60564061805881b701cc01c8447014d034e6a582631a21030e0d7803f058a0522039c07301530b5404dcd490b1e3582039c2d500e6342c2c78d1280e70b54039803904c6020401a8d5081030b4c16a813480e719540398d4104ca343a039c26304c23422032c68702dd018e820807280af0b4c1e64039807206cc0d882d305aa018c8c5912d01be00940f58081009219c40328a83013603ac054800f02e2015c46a40a9834a3f8a04dc03900c6462c16981b301be030c148915501a1019616991550072018c8c581b301be030c14882d5036244b401281eb003e0284040804900b219c406880eb035a2344458877719ee36c46f68ec71d823b140328ec2810306cc01c806301be462c16980c305220b548aa80d10355018e03185b31fc6003c1bc406385aa018c05482d322aa00e40d880d10135018e03181b300920f8c20d800f01520b4c8aa80390362023425485b303b6020437140a985a600e40d981b1220602a402483e3001e3dac0ea80a50dc62f940aa815081530b5416981b300b6010c1478f93001e3afa052d015163d027614882392099026e0408ea50b1a3b32045c23f0ea9012e838916d209900e62b381b105a60b5404d810f01b641c4025803f0116003c229903707c2069401c854300c602740828b76813b00fc2218b7701fa0e842898342811706c402582d505a6026c087907101b600e40d886a7011602741ab819b013102760d986711d7d022e0a4803f128a0b14424404b83620b54169809b021e036c02580390d4e106c22a800f22aa16cc0468081011616dc0b980cd1bd9022e0a580a50fb1020600a80a90115012e0d882d505a6026c08780db0ace40dc48a83e1034a00e412b804b00c606c483882d322aa06cc1e08fe308ae110c04e80d303ae008405081a7035a05b404041ad815207120d3c1730b6e2ddc0d3410f8ace07a47ab409b80c606cc02482d5035a0f6c169915505f20bdc0e590d704ae043c7f1809b12fe06ac0088bdd223d026e0d881ab070205cc04d816c8397023416a82d3036206ec0eb903f0042042c83880a116ee00fc23b8660835b0b4c16a825516420be403141a7860622aa0b9cb8b12b20a944c441719b6a37dc0b88eca82df3a6c3438dbb04ca3aca0b6c5b721ca2eb2032c16f00c90156014805482cf05e40d3415389e234ba08ccb2d02ce05b466140a78292029c44581cb1f7a223a053c0a710c2072c447885102e606b408c88811e6e1d4c43c41198576307c0a940a78396223c428817302c23f8c29f857f0b02222c44080e302320abc05381ef1f16052208cc1190396223c2a88fe30b0222042bf888b10a205cc41f822904e6052416283c50c5505ce0cc81d102c605ca0e8c5b302e5072e2db811882e706b45c04007844a038c1808006823306b44464099813205cc44040998132221c42f81190396221442f82a31029046608c884f0a0a3ed401f82bb045e2a4431c86370d2618b49138fbd1105072e04c8075110d026604c85b711090266872809882eb1c9c01b41738b7616f444380751109057e22a800a82bb21a400480cc82ab05542c782791d5505560aa858f04f235420aac1570b1e09e463d415199361d246b641379b5e0d6417183e080fb01f409b89aa8287050c0a8905f135d050e03e89ab028626a40a48009116610342eb899682a305d403ec151134a))) (q (q (ReplayFast.packedGroup 6 0x2e1a010c06524a20014052801f00420024005819900ca16cc1588f1704d9019600280a50b66007c0108009008b002c1ce4021800a02942d9801f20be0084055839c80430014005905f008a008400280a500ca183428a851103220c2c073406580420014052806503220f6c21184ef0ad9019600281e0808b417c00f8005014a130c265842301ba007405a8ad901062ab428c4021800a405400580210b2a19bc211800907b6037405a8980804300140059015014a008451a90292406002482f830a80430014005801f014a00840cc80090b66417c03282cf008a307c3c58eca80cb007c002800b004206640048083014a01e400e806520be0f6c2d980c1202a048c0258299055e2b8c3c581970682144c089838303fe027a022c005001640540c98115003a05d417784228043001400580a50f4200847a8803120be0ef42114021800a02943d085150a22145c06085b30032002483d819720be00140058182803f058400f901501560014052813d0c463e5c211802100ce0e140d0402189de467c33780c107b6431402280cb0705007e00280a500fe02ac0b08005014a02848098021003e01dc07a842301620392055c005001502a6158813c814b003c016409f947a1e2c5b28c250c661b0435d861b1e7a47341418950813b009c5c3409b84ee012428c401b8036393a039c0f923f5004e03984210136226404f841b014e029404e85991fc63e5c2bf801308750276210809c814b02942048884814b143443e856f081a02a204fc09b0836029c21080731132027c04c856f081a029401f850d10fa02a66328fbd112902961e28867103608143568856813f1084039809d8136424444c4073883601ca04dc5a70836029c2108b7c81170c548cc40338136029c04580330b6e211a04dc0330b76211a045d0e5108901461bc83e507c6014424a4033829200cc41e808b0a1a20ec41a8fbd0e8a210a045c03f006620f4045883b106a01d44228551072616f441b80a708563e5a009c4ef0025022e01f8033107a20d40458fbd1085022e24881e3029100ce54180a700ea00ca040c5bb21ca029a039c5bd014d0006213800080cb158c05540638536056a02cc42f02c5015e04180a68097001416b4039831602cc01f40058096001401c80df00ae16cc01a88510b7a215a01bcb7d014d0096012803680af00e400280408097001401c82d305aa417c0208fbd1fc6424429f8f570d8a143405c85bd148e28ec2e08a32808312149118a3e804b166c01282a9053e24fa01bc94714420a6c4ef4025838e275a002c2d3004a00e4002811b036a002416a8135006e012c02085970b5a04cc2d98505017e04c403180eb016a2b9c223877d029e379c6be82631bf901060128039000a046c0da80090ace015c01b8183004a00e4002811b036a00242b3805705a60b5401b80411d4a163c7634037804a00e4002811b036a00241598036809700e4002811b004a06d40bc82d305aa05ec0e4804b00b203ac1e485ad001201047a181d721ae1012020c0390082307a02cc1f10b063e52025c2d3004a00e4002811b036a002416a81350072001408d81b502f616cc01c8005023606d40bc82d305aa03ac05c9251008300942dd8172804b0b4c9288039004a029c04d8037800a046c00e8039036a0b4c16a8b2322061c9c01b80a502f207ac177842300c900967de8005023600e416981b5014e16b4012809e800b00e41698005009605ec02c80a700823ef47b580a88083001402c804b02f605e416982d50102022c03991030c4601040f58be301d5022e040800500b2012c0bd82d3013a440c05281d50dc5020602c82d305aa096404e4059800a012c0bd817900b200e416982d500123d5c12c80810a7e405404580eb0b62060c0ab8c6b185e099463a404b800a06bc16982d5009600242b3825502522c84055c0e105f2120a045cf430465012e02580050072029c045809d1f7a02a62d6809f813216f403a850d112a21f43a28148813b0b4c9288039014e026e2de801081170b4c16a805d22060094149829103aa131c29b808b0b420bca025c00500720b4c02580a70136027401280410c4616f444c409d85aa0b4c002895300e600540bf807501a203aa04dc04b015101ce2d98014809700140d7805900720b4c16a80091eae02042a28073009603aa039c00904b209540a6807303be376419a8b2104ce18347a18d771bca307c0bf80ec80e73d5c2a2826304c235d4025c17f018500967b5817b214100560a4804100e500161698025220607ac01282d305aa00e402c801500ba001404d8293009606f4045404b85a6012c16a80eb015a36a474380b702020b4c88182d501aa17b430781d5202a39c40e78c74813714fc29b804b0b32131c267828d037e02bc2d085af073a02b40e0400585a60094025910305aa017400a805905220a3c80a81bf03aa03ac0568c751b5239c474381570009012e0b3809c804b037c012801500720b4c16a804b1d4a026c7de81ef1d0e078c8488fe3015642b429f8da91eae038c60185bd1585026e00a82d500960b4c7528025013607bc74381e3007205dc0c68c470546051a04dc01505aa012c1698ea500720e7404f90ad013636a40718b971579027e16982d50b0603442b3813504aa08cc24b84810e09026e85690110971012e012801500720b4c16a804b01a6) (ReplayFast.packedGroup 6 0x5e00b80a700f216dc0038868802f16f403c400f9c2e366c0b48ce0800f483c00285b3001e00347de8a83097601140038017133626642e0899e802f003402280c709762a0c7de85b3001e001c80980171f1e03dc3b18148800f07bc8098007006a0afc021803d057e024c0508e9a8087010c024884c80870afc01ec09719f900d60bb80351436170450c4035858a078c7108ce502d201fa003c03502ee02440438007010500d610482bf006a023c0be806c806b00d40338753010900d615f80e300fe078c04f812f0085005e09e80b2801b3f8c0028035001a14fc25d83f30112160402280b321da00f42c78016801b00d4907853f006a003402382d1051e3dac106800f027603041bc40478a7e16047c7803509760224005816b0089003601a920f001a01160018138801b00340018148801b00d402582990a7e16047c784bb0112015c2bf8569008a01747bc831f008e025c006809506460c040c3400d8402139c0064047909a01b42a884e70bfd01162d9803500ae038c162800f1b7500d62d9806900be00d404685bd00ae15fc2cb809b005601dc2aa8229008e011403a80730011023603485bd00be00d4040407f9b3e43b474c858f1d0d015e2c0807f00ae02344b640a1954e078c517408d80ae15fc2c0853f0976483c4b188a5128225c44918097058a078c04481ef19c902268238fc1052d015e03f805700d33e5c02f8035014d015e2c0805701463e5c1df800f000a117a02bc07f0b0201a402b806900fe16047cb805f241e23e4463808d0d3e22e2034c4e900fe15fc2c08089014e01a455c89c10d1e0734360408989d215fc2c084bb00be02c405080670112021410092248143154405a8149014202ea05ac4e90402000c441922510ed02c6047899b13b61a7c517407f8b7a11142c0805f1f2e00d403f400783c613ec003402d8006029a015c02b005900de0158036804b00ac01240af80560672008c02b002102b601581a0815700ac1ce404180560102054c02b0305029601582f2814300ac28e409f80562c6a04ec02b168d026e0158844812b00ac523409180562882047c02b147502360158904811300ac4e1408780562982042c02b1551020e0158a68810300ac42b407f8056221203cc02b10cd01de015889480eb00ac439406d805628ca034c02b1575019e0158ac280cb00ac15b40638056226444984b1103900361e2850108fe146c294800c80bf0abc010405d8006203202ace4f08963bc2024c2a5057e082478c404788ca49fa022c3c50ade119429680848013002443e400180022262021c6671f7e43ea01ecb2d0232378c0b28cec805b004c211402b800600260408001a0be000c01e800106b6188c2af84ed21ca49444348033103a0a642aa822b09d208141a5800900560264285889708ca052427d862110b100ae2748b4b07d219fc232861b010d0026434822b0aaa0d6c449846307d20264034849d061e49ca000c623005a010c78b807520be00045298a17001223747bf8035027a049c0638e008003417c004855f008e27dc477873b00c618dc31680450b3e12fc000802b01460aec0474045a0be002402388ef083a00ac09e80350089011e7bf81a8808b04b415d8e00808700b478b8a9b1efe00b478b8a9b24363c5c2cd813f006a3c5c2cd813f001223d402181250c4604f40e18e00808700b43118a7914b215747f8921b0c46011a016c623005a010c52c804520be011e434815d001200d4210813d1c21011627a8f668087417c78b80430aa6118c3b58a170ae22a0c7de84bb014605dc52683c521964792021c0751e2e278c004803511ba1dac50b903d018e09cc0bb855b028500b6016803d80ea417c87281a8805b3c5c2cd813f20be002447a89fd04560a744b084e32426018a000c0011f1100ae00188528043012c016802b046200c402f84c7099e010c836809b06760304010402d8462159c7ab825d00be09dc09581ba805700f42b383cd0056000c01b402b80563f8c91b8f97009614f426c827700e200741dc82e502ea10ea015ce5b005a08c42b384d9041a082c023812b003a075c172825d00560304836403d80e2012a017c055210100b613b80dd00b9008626c820d0416025200fcf510301006617d804a80070014010802d003e117c02d80910a2a0efc04685110006037400c4003800a000c0db82cf0cde0484062811f020d00660028021005a007c22f83c100620b5c0028021005a007c22f805b01b243941e080310122144428b83bf011a145415b8599003211dc8e24021803e001422c8baf0b660084167803d0ace0abc59580dd005e079481b878b00920e02017c19920e200ba01ecbaf08b200240cc802f225a2caa017c641205201b2010c01f000a11642d98baf00d60f24001804b023a00842b38089206e02340248af70b1648f40174021801244b47a886410331007e032801f088a108c2778077008a008400280a50b661e8428883690d1a04340c18066803f0194010801f01560664041842300120f2403c8567007a007203bc005001600140108045013a03a2022c04521a6405400280a50321011600280a500ca16cc00f804480cb001405285b3003e417c0049251056201940cc80770c1a40543f385bb019901de82f800924a20ac40108005014a04f45c34065a4a2417c0048021000a029407980a9011a)) (q (ReplayFast.packedGroup 5 0x61401e8106801705040af845907760efc06e80c100ca166408680ef002e00f408f8137008a1d0c2a780af0b6e0a6400640018012009c002814100b60eec28885150006000406e811500ca166407380388003000c0028009004e05041df85150a22016c0a4815f08b20eec28b8007059e0a6409083e306f2067c24a800b000204241f2854f015e16dc006c88720ea21d2005c15f1f26040c1bc80070e86068c05e8029005e2f944318032801300140058009006e0f040a04009801200ec0254009801e00340018005008205041dd8009007d003e006800b21220014007801d01e2010c023400f80420062006c00b00420014012800d001e10cc32580350039003e00580250056003c0088005088a424400a87728023001422290910732006a007c00500160094010800d002200ac222909120f214fc0099103051e07542bd82d7019200540558005249a054c00782450149004e001800b00561114012800500420044230801f20f214e4016909100f6042c01180e503aa0bf48ba8517002500b60058025000a00441dc830d0af641e429f804c8023004403086d480570094005802b084a00b2015c021001600940068003000a00d400883570056029a008c03b05ad00368488005205228d422091990116013c1888175001a0042012c025008200ae005800502820efc0af804b06721d0c01d80311ef24142012c00b21220f240108005004a0b5c015804100b610a422783bf023a3de46144041801600de84880468057461c1ab4025800a05040108327004a002c1e4802b04ea10fa015c00300560de2012c00b00420d5c8c3804a803f00ac81b401b80aa005602080ab058a02b2009c0a90ee50036067801b013a005401282c700f9002e0108003000a00cc0a48001001a007c009800b1f2601ac1f1828f02820b9c26780530a2e0eec0288469015e16dc031400b801a000c002800a8027000c0098037202a007c000800d000a3e4c0358653051d00de00180010522007c00680051f26002e0058036803f000c0108001003e012a010c003009600840248001212200da024c00500e20502013c003006e01240139091001a0002024c5b3008f000c01b4045834a45e2021c429031d00f61cb82dd0ca100d61dc91d2802f0e5416f4015813a035c012400180020262008c003014e00041dd8f850131002600283088003002400880010aa2005c42c881d006a002400a4035845e01bc00040118b6e0044004c009007e005c01a8081045e0aec0a48209025e1fb479640358b7a001c0534009801216cc2de8058801314340048fbd00ee0c0427c8007014e10341e2838f01f61ad41d6873f00e9) (ReplayFast.packedGroup 1 0x3000a00241678027000e050428b85150a22016c000814102be11641df8149001604841f18103018a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25095 : (runProg 6 (evenMask 217) (s25095,get4 s25095 0) p25095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h45 h46 h47 h60 h64 h78 h88 h91 h95 h96 h106 h108 h109 h120
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1226 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25095 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4745 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1027 53),Z5366,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2236 u108 108),(R (R Z6690 u46 46) u47 47),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3469,(R (R Z7367 u47 47) u95 95),Z3469,Z3469⟩⟩,⟨⟨Z228,(R Z4869 u78 78),Z228,Z228⟩,⟨(R Z1470 u61 61),Z5654,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2602,(R Z6843 u108 108),Z2602,Z2602⟩,⟨Z3739,(R (R Z7557 u46 46) u108 108),Z3739,Z3739⟩⟩,⟨⟨(R u4 Z548 4),Z5011,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1782,Z6034,Z1782,Z1782⟩,⟨(R u53 Z2822 53),(R (R Z7028 u47 47) u108 108),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R Z4054 u87 87),(R (R Z7808 u46 46) u108 108),(R Z4054 u87 87),(R Z4054 u87 87)⟩⟩,⟨⟨Z740,(R Z5181 u86 86),Z740,Z740⟩,⟨Z1971,(R Z6338 u47 47),Z1971,Z1971⟩,⟨(R u121 Z3037 121),(R Z7185 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R Z4324 u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4769 u78 78) u87 87) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1151 u24 24),(R Z5429 u91 91),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2391 106),(R Z6739 u95 95),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3540,(R Z7414 u95 95),Z3540,Z3540⟩⟩,⟨⟨(R (R Z328 u72 72) u87 87),(R Z4909 u86 86),(R (R Z328 u72 72) u87 87),(R (R Z328 u72 72) u87 87)⟩,⟨Z1508,Z5707,Z1508,Z1508⟩,⟨Z2670,(R Z6879 u46 46),Z2670,Z2670⟩,⟨Z3823,(R (R Z7623 u46 46) u108 108),Z3823,Z3823⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z5059 u86 86) u87 87),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1818,Z6118,Z1818,Z1818⟩,⟨(R u57 Z2920 57),(R Z7063 u108 108),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4122 u86 86) u87 87)⟩,⟨⟨Z773,(R (R Z5220 u87 87) u91 91),Z773,Z773⟩,⟨Z2021,Z6426,Z2021,Z2021⟩,⟨(R Z3206 u128 128),Z7221,(R Z3206 u128 128),(R Z3206 u128 128)⟩,Z4414⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4793 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1300,(R Z5493 u91 91),Z1300,Z1300⟩,⟨Z2452,(R Z6770 u95 95),Z2452,Z2452⟩,⟨Z3613,(R Z7449 u46 46),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z418 65),(R Z4935 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1568,Z5806,Z1568,Z1568⟩,⟨(R u117 Z2738 117),Z6917,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3877,(R Z7733 u95 95),Z3877,Z3877⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5093 u86 86) u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u68 Z1863 68),(R Z6214 u108 108),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2939 121),(R Z7098 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4188 u86 86)⟩,⟨⟨(R u65 Z851 65),(R Z5278 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u120 Z2073 120),Z6546,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3319,(R Z7278 u108 108),Z3319,Z3319⟩,Z4604⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4819 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1346,Z5540,Z1346,Z1346⟩,⟨Z2507,Z6796,Z2507,Z2507⟩,⟨Z3686,(R (R Z7479 u46 46) u108 108),Z3686,Z3686⟩⟩,⟨⟨Z493,Z4972,Z493,Z493⟩,⟨(R u65 Z1700 65),Z5970,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2759 53),(R Z6950 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨(R Z3994 u78 78),(R (R Z7763 u46 46) u47 47),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩,⟨⟨Z705,(R Z5137 u86 86),Z705,Z705⟩,⟨(R Z1945 u46 46),(R Z6282 u47 47),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2979 121),(R (R Z7140 u95 95) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4248 u87 87)⟩,⟨⟨Z924,(R Z5326 u91 91),Z924,Z924⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6614 u46 46),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3382,Z7343,Z3382,Z3382⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4751 u78 78) u86 86) u87 87),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1038 53),Z5388,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2240 u108 108),Z6716,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3475,(R Z7385 u47 47),Z3475,Z3475⟩⟩,⟨⟨(R (R (R Z275 u72 72) u78 78) u86 86),(R Z4883 u78 78),(R (R (R Z275 u72 72) u78 78) u86 86),(R (R (R Z275 u72 72) u78 78) u86 86)⟩,⟨Z1479,Z5673,Z1479,Z1479⟩,⟨Z2611,(R Z6850 u95 95),Z2611,Z2611⟩,⟨Z3775,Z7580,Z3775,Z3775⟩⟩,⟨⟨(R u4 Z557 4),Z5036,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1790,Z6044,Z1790,Z1790⟩,⟨(R u117 Z2843 117),Z7040,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z4066,(R (R Z7833 u46 46) u108 108),Z4066,Z4066⟩⟩,⟨⟨Z749,(R Z5192 u86 86),Z749,Z749⟩,⟨Z1976,Z6358,Z1976,Z1976⟩,⟨(R u60 Z3066 60),Z7192,(R u60 Z3066 60),(R u60 Z3066 60)⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4775 u78 78) u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1239 57),(R Z5447 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2434,Z6746,Z2434,Z2434⟩,⟨Z3568,Z7434,Z3568,Z3568⟩⟩,⟨⟨(R u4 Z335 4),(R Z4915 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1518,Z5723,Z1518,Z1518⟩,⟨(R u120 Z2704 120),Z6891,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3837,(R Z7693 u46 46),Z3837,Z3837⟩⟩,⟨⟨(R u45 Z606 45),(R (R Z5071 u86 86) u87 87),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R u4 Z1828 4),(R Z6150 u108 108),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2927 57),Z7069,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4132 u86 86) u91 91)⟩,⟨⟨(R Z782 u32 32),(R Z5226 u87 87),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z2027,Z6494,Z2027,Z2027⟩,⟨(R u64 Z3220 64),(R Z7239 u95 95),(R u64 Z3220 64),(R u64 Z3220 64)⟩,Z4488⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4799 u78 78) u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1311,(R Z5502 u91 91),Z1311,Z1311⟩,⟨Z2472,Z6777,Z2472,Z2472⟩,⟨Z3641,(R Z7455 u95 95),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z428 65),Z4945,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1572,Z5841,Z1572,Z1572⟩,⟨(R u117 Z2742 117),(R Z6927 u108 108),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3883,(R (R Z7737 u46 46) u95 95),Z3883,Z3883⟩⟩,⟨⟨Z655,(R (R Z5101 u86 86) u91 91),Z655,Z655⟩,⟨(R u53 Z1877 53),Z6234,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u121 Z2943 121),(R Z7119 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4198 u87 87)⟩,⟨⟨Z869,(R Z5297 u87 87),Z869,Z869⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6554 u46 46),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3335,Z7296,Z3335,Z3335⟩,Z4616⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4825 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1363,Z5557,Z1363,Z1363⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6808,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3696,(R Z7484 u46 46),Z3696,Z3696⟩⟩,⟨⟨Z517,Z4991,Z517,Z517⟩,⟨Z1718,Z5990,Z1718,Z1718⟩,⟨(R u53 Z2763 53),(R Z6966 u108 108),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R Z4016 u78 78),(R (R Z7782 u95 95) u108 108),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩,⟨⟨Z710,(R Z5146 u86 86),Z710,Z710⟩,⟨Z1952,Z6298,Z1952,Z1952⟩,⟨Z2999,(R Z7158 u108 108),Z2999,Z2999⟩,(R Z4256 u91 91)⟩,⟨⟨Z942,Z5333,Z942,Z942⟩,⟨(R u106 Z2187 106),(R Z6638 u46 46),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3413,(R Z7349 u46 46),Z3413,Z3413⟩,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4756 u78 78) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1093,Z5407,Z1093,Z1093⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6725,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3498,(R (R Z7392 u46 46) u47 47),Z3498,Z3498⟩⟩,⟨⟨Z289,(R Z4892 u78 78),Z289,Z289⟩,⟨(R Z1496 u95 95),Z5687,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2639,(R Z6854 u95 95),Z2639,Z2639⟩,⟨Z3787,(R Z7588 u95 95),Z3787,Z3787⟩⟩,⟨⟨(R u4 Z564 4),Z5042,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1802,Z6070,Z1802,Z1802⟩,⟨(R u120 (R u88 Z2895 88) 120),Z7047,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩,⟨Z4088,(R (R (R Z7843 u46 46) u47 47) u108 108),Z4088,Z4088⟩⟩,⟨⟨(R Z755 u95 95),(R Z5201 u87 87),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R Z2001 u47 47),Z6374,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u60 Z3072 60),(R Z7197 u108 108),(R u60 Z3072 60),(R u60 Z3072 60)⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4782 u78 78) u87 87),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1268 121),(R Z5457 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2444,(R Z6759 u108 108),Z2444,Z2444⟩,⟨Z3586,(R Z7440 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4922 u87 87) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1530 96),Z5737,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u53 Z2726 53),Z6902,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3858,(R (R Z7700 u95 95) u108 108),Z3858,Z3858⟩⟩,⟨⟨(R u45 Z618 45),(R Z5076 u86 86),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R u4 Z1836 4),Z6176,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2931 121),Z7076,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4156 u86 86)⟩,⟨⟨(R u96 Z794 96),(R Z5234 u87 87),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z2055 u56 56),Z6510,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z7248 u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩,Z4510⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4806 u78 78) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1326,Z5525,Z1326,Z1326⟩,⟨Z2484,Z6783,Z2484,Z2484⟩,⟨Z3649,(R Z7459 u95 95),Z3649,Z3649⟩⟩,⟨⟨Z461,(R Z4952 u91 91),Z461,Z461⟩,⟨(R u96 Z1644 96),Z5852,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u117 Z2747 117),Z6935,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3887,(R Z7750 u46 46),Z3887,Z3887⟩⟩,⟨⟨Z663,(R Z5108 u86 86),Z663,Z663⟩,⟨(R u117 Z1903 117),Z6254,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7125 u47 47),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩,(R Z4220 u87 87)⟩,⟨⟨Z888,(R Z5305 u87 87),Z888,Z888⟩,⟨(R u121 Z2125 121),(R Z6574 u95 95),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3352,(R Z7302 u108 108),Z3352,Z3352⟩,Z4656⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4844 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1394,Z5570,Z1394,Z1394⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6816,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3722,(R Z7513 u95 95),Z3722,Z3722⟩⟩,⟨⟨Z526,Z4997,Z526,Z526⟩,⟨(R u106 Z1740 106),Z6002,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2784 117),(R Z6988 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨(R Z4032 u78 78),(R (R (R Z7788 u47 47) u95 95) u108 108),(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩,⟨⟨Z717,(R Z5160 u86 86),Z717,Z717⟩,⟨Z1959,(R Z6314 u95 95),Z1959,Z1959⟩,⟨(R u60 (R u57 Z3003 57) 60),(R (R Z7167 u46 46) u47 47),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩,Z4288⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z5352,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z2210 u47 47),(R Z6658 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3424,Z7356,Z3424,Z3424⟩,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4763 u78 78) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,(R Z5420 u91 91),Z1101,Z1101⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z6733,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3530,(R Z7406 u108 108),Z3530,Z3530⟩⟩,⟨⟨Z302,(R Z4903 u78 78),Z302,Z302⟩,⟨Z1500,Z5696,Z1500,Z1500⟩,⟨Z2662,(R (R Z6874 u46 46) u108 108),Z2662,Z2662⟩,⟨Z3803,(R (R Z7600 u95 95) u108 108),Z3803,Z3803⟩⟩,⟨⟨(R u68 Z580 68),Z5050,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1814,(R Z6092 u47 47),Z1814,Z1814⟩,⟨(R (R u120 Z2906 120) u128 128),Z7055,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩,Z4113⟩,⟨⟨Z759,(R (R Z5211 u87 87) u91 91),Z759,Z759⟩,⟨Z2008,Z6406,Z2008,Z2008⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7205,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,Z4380⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4787 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1280 121),(R Z5476 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2448 u109 109),Z6765,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3594,Z7445,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z392 1),(R Z4928 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1564,Z5797,Z1564,Z1564⟩,⟨(R u53 Z2732 53),(R Z6908 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3868,(R (R Z7723 u46 46) u108 108),Z3868,Z3868⟩⟩,⟨⟨(R Z646 u78 78),(R Z5083 u86 86),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u68 Z1851 68),Z6194,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2935 121),Z7080,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4172 u86 86)⟩,⟨⟨(R u65 Z840 65),(R Z5256 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u120 Z2062 120),Z6526,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u64 Z3267 64),(R (R Z7260 u95 95) u108 108),(R u64 Z3267 64),(R u64 Z3267 64)⟩,Z4548⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4812 u78 78) u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1337,Z5531,Z1337,Z1337⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6789 u46 46),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3680,(R Z7470 u46 46),Z3680,Z3680⟩⟩,⟨⟨(R u106 Z470 106),(R Z4964 u91 91),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u1 Z1663 1),Z5954,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2751 117),(R Z6941 u108 108),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨(R (R Z3978 u78 78) u86 86),(R Z7756 u47 47),(R (R Z3978 u78 78) u86 86),(R (R Z3978 u78 78) u86 86)⟩⟩,⟨⟨(R Z675 u46 46),(R Z5114 u86 86),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1919 u109 109),Z6270,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2953 57),(R Z7133 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4236 u87 87)⟩,⟨⟨(R Z915 u86 86),(R Z5315 u91 91),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u106 Z2179 106),(R (R Z6592 u47 47) u95 95),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3372,Z7321,Z3372,Z3372⟩,Z4672⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4852 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R (R Z1444 u84 84) u91 91) u124 124),Z5576,(R (R (R Z1444 u84 84) u91 91) u124 124),(R (R (R Z1444 u84 84) u91 91) u124 124)⟩,⟨Z2582,(R Z6835 u46 46),Z2582,Z2582⟩,⟨Z3733,(R (R Z7535 u46 46) u95 95),Z3733,Z3733⟩⟩,⟨⟨(R Z543 u91 91),Z5005,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u106 Z1752 106),(R Z6016 u46 46),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2818 53),(R Z6997 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨(R Z4044 u78 78),Z7797,(R Z4044 u78 78),(R Z4044 u78 78)⟩⟩,⟨⟨Z732,(R Z5173 u86 86),Z732,Z732⟩,⟨Z1966,Z6326,Z1966,Z1966⟩,⟨(R u57 Z3013 57),Z7178,(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4308⟩,⟨⟨(R u4 Z984 4),Z5358,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2228,(R (R Z6674 u46 46) u108 108),Z2228,Z2228⟩,⟨Z3430,(R Z7362 u95 95),Z3430,Z3430⟩,(R Z4739 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4746 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1030 53),Z5371,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z2237 u108 108),(R Z6694 u46 46),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3470,(R Z7368 u95 95),Z3470,Z3470⟩⟩,⟨⟨Z248,(R Z4871 u78 78),Z248,Z248⟩,⟨(R Z1471 u61 61),Z5656,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2607,(R Z6844 u46 46),Z2607,Z2607⟩,⟨Z3741,(R Z7562 u46 46),Z3741,Z3741⟩⟩,⟨⟨(R u4 Z551 4),Z5022,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1787,Z6036,Z1787,Z1787⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7029 u108 108),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨(R Z4056 u87 87),(R Z7810 u108 108),(R Z4056 u87 87),(R Z4056 u87 87)⟩⟩,⟨⟨Z742,(R Z5182 u86 86),Z742,Z742⟩,⟨Z1973,(R Z6340 u47 47),Z1973,Z1973⟩,⟨(R u121 Z3039 121),Z7186,(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4770 u78 78) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1153 u24 24),(R Z5430 u91 91),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z6743 u108 108),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3543,(R Z7418 u108 108),Z3543,Z3543⟩⟩,⟨⟨(R Z329 u72 72),(R Z4910 u86 86),(R Z329 u72 72),(R Z329 u72 72)⟩,⟨Z1509,Z5718,Z1509,Z1509⟩,⟨(R u60 Z2675 60),Z6884,(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3830,(R Z7625 u108 108),Z3830,Z3830⟩⟩,⟨⟨Z599,(R (R Z5064 u86 86) u87 87),Z599,Z599⟩,⟨(R u4 Z1822 4),Z6130,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2921 57),(R Z7064 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4124 u86 86) u87 87)⟩,⟨⟨(R Z779 u32 32),(R (R Z5221 u87 87) u91 91),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z2023,(R Z6430 u108 108),Z2023,Z2023⟩,⟨(R Z3207 u128 128),(R Z7223 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩,Z4416⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4794 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1302,(R Z5497 u91 91),Z1302,Z1302⟩,⟨(R Z2453 u109 109),(R Z6774 u108 108),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3620,(R Z7450 u47 47),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z421 65),(R Z4936 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1569,Z5809,Z1569,Z1569⟩,⟨(R u117 Z2739 117),Z6921,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3878,(R Z7734 u95 95),Z3878,Z3878⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5095 u86 86) u91 91),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1865 u108 108),(R Z6218 u46 46),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 Z2940 121),(R Z7103 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4190 u87 87)⟩,⟨⟨(R u65 Z854 65),(R Z5283 u87 87),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2078 u72 72),Z6548,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨Z3323,(R (R Z7283 u46 46) u108 108),Z3323,Z3323⟩,Z4613⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u84 84),(R Z4820 u78 78),(R (R (R u68 Z174 68) u72 72) u84 84),(R (R (R u68 Z174 68) u72 72) u84 84)⟩,⟨Z1347,Z5541,Z1347,Z1347⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6797 u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3689,(R (R Z7480 u47 47) u108 108),Z3689,Z3689⟩⟩,⟨⟨Z512,Z4974,Z512,Z512⟩,⟨(R u65 Z1703 65),Z5974,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2760 53),(R Z6956 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨(R Z3996 u78 78),(R Z7764 u46 46),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩,⟨⟨Z706,(R Z5139 u86 86),Z706,Z706⟩,⟨(R Z1948 u46 46),(R Z6284 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7141 u46 46) u95 95),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,(R Z4250 u87 87)⟩,⟨⟨Z935,Z5328,Z935,Z935⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6618 u47 47),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3384,(R Z7344 u95 95),Z3384,Z3384⟩,Z4690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4752 u78 78) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1067 117),Z5389,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2241,Z6717,Z2241,Z2241⟩,⟨Z3488,(R (R Z7388 u46 46) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R (R Z277 u72 72) u86 86),(R Z4884 u78 78),(R (R Z277 u72 72) u86 86),(R (R Z277 u72 72) u86 86)⟩,⟨Z1481,Z5675,Z1481,Z1481⟩,⟨Z2623,(R (R Z6851 u95 95) u108 108),Z2623,Z2623⟩,⟨Z3778,Z7582,Z3778,Z3778⟩⟩,⟨⟨(R u4 Z560 4),Z5037,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1793,Z6046,Z1793,Z1793⟩,⟨(R u117 Z2844 117),Z7042,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z4068,(R (R Z7834 u47 47) u108 108),Z4068,Z4068⟩⟩,⟨⟨(R Z752 u95 95),(R Z5194 u87 87),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1977,Z6362,Z1977,Z1977⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7193 u95 95),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4777 u78 78) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1242 57),(R Z5452 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2435,Z6751,Z2435,Z2435⟩,⟨Z3574,(R Z7435 u95 95),Z3574,Z3574⟩⟩,⟨⟨(R u4 Z339 4),(R Z4919 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1519,Z5724,Z1519,Z1519⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z6892 u95 95),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨Z3839,(R Z7694 u47 47),Z3839,Z3839⟩⟩,⟨⟨(R u45 Z608 45),(R (R Z5072 u86 86) u87 87),(R u45 Z608 45),(R u45 Z608 45)⟩,⟨(R u4 Z1831 4),Z6170,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2928 57),Z7071,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4136 u86 86)⟩,⟨⟨(R Z783 u32 32),(R Z5228 u87 87),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2028,(R Z6497 u95 95),Z2028,Z2028⟩,⟨(R (R Z3237 u47 47) u61 61),Z7242,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩,Z4496⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4801 u78 78) u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1313,(R Z5508 u91 91),Z1313,Z1313⟩,⟨(R u64 Z2473 64),Z6779,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3642,(R (R Z7456 u95 95) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z436,Z4946,Z436,Z436⟩,⟨Z1573,Z5842,Z1573,Z1573⟩,⟨(R u117 Z2743 117),(R Z6928 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3884,(R (R Z7738 u47 47) u95 95),Z3884,Z3884⟩⟩,⟨⟨Z657,(R Z5103 u86 86),Z657,Z657⟩,⟨(R u53 (R u45 Z1879 45) 53),Z6236,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u121 Z2944 121),Z7122,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4200 u87 87)⟩,⟨⟨Z877,(R Z5298 u87 87),Z877,Z877⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6556 u46 46),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3337,Z7297,Z3337,Z3337⟩,Z4620⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4838 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1364,Z5558,Z1364,Z1364⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6809 u95 95),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3718,Z7490,Z3718,Z3718⟩⟩,⟨⟨Z518,Z4993,Z518,Z518⟩,⟨(R Z1734 u42 42),Z5992,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6982,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨(R Z4024 u78 78),(R (R Z7783 u46 46) u95 95),(R Z4024 u78 78),(R Z4024 u78 78)⟩⟩,⟨⟨Z711,(R Z5147 u86 86),Z711,Z711⟩,⟨Z1954,Z6306,Z1954,Z1954⟩,⟨(R u60 (R u57 Z3000 57) 60),(R (R Z7163 u46 46) u108 108),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩,Z4258⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z5335,(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z6642 u47 47),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3415,(R Z7350 u47 47),Z3415,Z3415⟩,Z4706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4757 u78 78) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1097 u24 24),Z5410,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R Z6726 u108 108),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3500,(R Z7395 u47 47),Z3500,Z3500⟩⟩,⟨⟨Z291,(R Z4893 u78 78),Z291,Z291⟩,⟨(R Z1497 u95 95),Z5688,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2649,(R Z6858 u108 108),Z2649,Z2649⟩,⟨Z3789,(R Z7593 u46 46),Z3789,Z3789⟩⟩,⟨⟨(R u4 Z566 4),Z5045,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1805,Z6078,Z1805,Z1805⟩,⟨(R u120 (R u88 Z2898 88) 120),(R Z7048 u108 108),(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩,⟨Z4096,(R (R Z7844 u46 46) u108 108),Z4096,Z4096⟩⟩,⟨⟨(R Z756 u95 95),(R Z5206 u87 87),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R Z2003 u47 47),Z6378,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u60 Z3076 60),(R Z7198 u46 46),(R u60 Z3076 60),(R u60 Z3076 60)⟩,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4783 u78 78) u87 87),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1270 121),(R Z5462 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2445,(R Z6760 u46 46),Z2445,Z2445⟩,⟨Z3589,(R Z7441 u47 47),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z352 4),(R Z4923 u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1533,Z5741,Z1533,Z1533⟩,⟨(R u53 Z2728 53),Z6904,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3860,(R (R Z7701 u46 46) u95 95),Z3860,Z3860⟩⟩,⟨⟨(R u45 Z619 45),(R Z5077 u86 86),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨(R u4 Z1837 4),Z6178,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 Z2932 121),(R Z7077 u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4162 u86 86)⟩,⟨⟨(R u96 Z803 96),(R Z5249 u87 87),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z2056 u56 56),(R Z6514 u108 108),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7253 u46 46),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩,Z4520⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4807 u78 78) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1328,Z5526,Z1328,Z1328⟩,⟨Z2489,(R Z6784 u95 95),Z2489,Z2489⟩,⟨Z3651,(R Z7463 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R Z462 u42 42),(R Z4954 u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z5855,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u117 Z2748 117),Z6936,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3889,(R Z7751 u47 47),Z3889,Z3889⟩⟩,⟨⟨Z664,(R Z5109 u86 86),Z664,Z664⟩,⟨(R u117 Z1907 117),Z6256,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u60 (R u57 Z2948 57) 60),Z7126,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩,(R Z4226 u87 87)⟩,⟨⟨Z899,(R Z5306 u87 87),Z899,Z899⟩,⟨(R u106 Z2167 106),(R (R Z6582 u95 95) u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3353,(R Z7303 u46 46),Z3353,Z3353⟩,Z4666⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4847 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u60 Z1398 60),Z5571,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2560,Z6829,Z2560,Z2560⟩,⟨Z3725,(R Z7518 u46 46),Z3725,Z3725⟩⟩,⟨⟨Z532,Z5000,Z532,Z532⟩,⟨(R u106 Z1743 106),Z6006,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2785 117),(R Z6989 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨(R Z4041 u78 78),(R (R Z7789 u95 95) u108 108),(R Z4041 u78 78),(R Z4041 u78 78)⟩⟩,⟨⟨Z719,(R Z5163 u86 86),Z719,Z719⟩,⟨Z1961,(R Z6316 u95 95),Z1961,Z1961⟩,⟨(R u57 Z3010 57),Z7173,(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4290⟩,⟨⟨(R u4 Z973 4),Z5354,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2212 u47 47),(R Z6662 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3425,(R Z7357 u108 108),Z3425,Z3425⟩,(R (R Z4733 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4766 u78 78) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1102 u24 24),(R Z5422 u91 91),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u106 Z2385 106),Z6735,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3531,Z7409,Z3531,Z3531⟩⟩,⟨⟨Z303,(R (R Z4904 u86 86) u87 87),Z303,Z303⟩,⟨Z1505,Z5697,Z1505,Z1505⟩,⟨Z2665,(R (R Z6875 u47 47) u108 108),Z2665,Z2665⟩,⟨Z3806,(R (R Z7601 u46 46) u95 95),Z3806,Z3806⟩⟩,⟨⟨(R u68 Z583 68),Z5056,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1815,Z6106,Z1815,Z1815⟩,⟨(R u57 Z2916 57),Z7057,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4116⟩,⟨⟨Z760,(R (R Z5213 u87 87) u91 91),Z760,Z760⟩,⟨Z2010,Z6410,Z2010,Z2010⟩,⟨Z3158,(R Z7206 u95 95),Z3158,Z3158⟩,Z4388⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4788 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1282 u91 91),(R Z5479 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2449 u109 109),Z6766,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3595,Z7446,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z395 1),(R Z4930 u87 87),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1565,Z5800,Z1565,Z1565⟩,⟨(R u53 Z2735 53),(R Z6912 u108 108),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3873,(R (R Z7724 u47 47) u108 108),Z3873,Z3873⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5086 u86 86),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u68 Z1854 68),Z6202,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2936 121),(R Z7086 u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4182 u86 86)⟩,⟨⟨(R u65 Z843 65),(R Z5257 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 Z2064 120),(R Z6536 u95 95),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R (R Z7261 u46 46) u95 95),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩,Z4552⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4814 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1338,Z5533,Z1338,Z1338⟩,⟨(R Z2504 u128 128),(R Z6790 u47 47),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3682,(R Z7474 u108 108),Z3682,Z3682⟩⟩,⟨⟨(R u106 Z476 106),(R Z4965 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u65 Z1689 65),Z5958,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2752 117),(R Z6942 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨(R Z3986 u78 78),(R (R Z7759 u46 46) u108 108),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩,⟨⟨(R Z676 u46 46),(R Z5129 u86 86),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1924,(R Z6274 u108 108),Z1924,Z1924⟩,⟨(R u57 Z2955 57),(R Z7134 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4245 u87 87)⟩,⟨⟨(R (R Z916 u84 84) u86 86),(R Z5318 u91 91),(R (R Z916 u84 84) u86 86),(R (R Z916 u84 84) u86 86)⟩,⟨(R u106 Z2180 106),Z6602,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3373,Z7322,Z3373,Z3373⟩,Z4674⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4854 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1447,Z5579,Z1447,Z1447⟩,⟨Z2585,(R Z6836 u47 47),Z2585,Z2585⟩,⟨Z3735,(R (R Z7536 u47 47) u95 95),Z3735,Z3735⟩⟩,⟨⟨(R Z544 u91 91),Z5006,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u106 Z1755 106),(R Z6018 u47 47),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2819 53),(R (R Z7004 u95 95) u108 108),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R Z4046 u78 78),(R Z7798 u108 108),(R Z4046 u78 78),(R Z4046 u78 78)⟩⟩,⟨⟨Z735,(R Z5176 u86 86),Z735,Z735⟩,⟨Z1968,(R Z6330 u108 108),Z1968,Z1968⟩,⟨(R u57 Z3014 57),(R Z7179 u95 95),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4310⟩,⟨⟨(R u4 Z986 4),Z5361,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2232,(R (R Z6678 u47 47) u108 108),Z2232,Z2232⟩,⟨Z3451,(R Z7364 u95 95),Z3451,Z3451⟩,(R Z4740 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4749 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1032 53),Z5372,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2238 u108 108),(R Z6702 u47 47),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3471,(R Z7383 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z249,(R Z4874 u78 78),Z249,Z249⟩,⟨(R Z1472 u61 61),Z5661,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2608,(R Z6845 u47 47),Z2608,Z2608⟩,⟨Z3756,Z7578,Z3756,Z3756⟩⟩,⟨⟨(R u4 Z554 4),Z5027,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1788,Z6040,Z1788,Z1788⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7031 u46 46) u47 47),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨(R Z4062 u91 91),(R Z7818 u108 108),(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩,⟨⟨Z744,(R Z5185 u86 86),Z744,Z744⟩,⟨Z1974,Z6342,Z1974,Z1974⟩,⟨(R (R Z3050 u91 91) u124 124),Z7189,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4772 u78 78) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1155,(R Z5443 u91 91),Z1155,Z1155⟩,⟨Z2432,(R Z6744 u46 46),Z2432,Z2432⟩,⟨Z3563,(R Z7419 u46 46),Z3563,Z3563⟩⟩,⟨⟨(R (R Z330 u72 72) u87 87),(R Z4912 u86 86),(R (R Z330 u72 72) u87 87),(R (R Z330 u72 72) u87 87)⟩,⟨Z1510,Z5719,Z1510,Z1510⟩,⟨(R u120 Z2693 120),Z6886,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3833,(R Z7688 u95 95),Z3833,Z3833⟩⟩,⟨⟨Z602,(R (R Z5066 u86 86) u87 87),Z602,Z602⟩,⟨(R u4 Z1825 4),Z6138,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2922 57),(R Z7065 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4128 u86 86)⟩,⟨⟨Z780,(R Z5223 u87 87),Z780,Z780⟩,⟨Z2025,(R Z6434 u46 46),Z2025,Z2025⟩,⟨(R Z3208 u128 128),Z7225,(R Z3208 u128 128),(R Z3208 u128 128)⟩,Z4418⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4797 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1305,(R Z5498 u91 91),Z1305,Z1305⟩,⟨Z2454,(R Z6775 u46 46),Z2454,Z2454⟩,⟨Z3633,Z7451,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z424 65),Z4938,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1570,Z5810,Z1570,Z1570⟩,⟨(R u117 Z2740 117),Z6922,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3881,(R Z7735 u95 95),Z3881,Z3881⟩⟩,⟨⟨Z653,(R (R Z5096 u86 86) u91 91),Z653,Z653⟩,⟨Z1871,(R Z6222 u47 47),Z1871,Z1871⟩,⟨(R u121 Z2941 121),(R Z7104 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4194 u87 87) u91 91)⟩,⟨⟨Z859,(R Z5284 u87 87),Z859,Z859⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z6550 u108 108),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨Z3327,(R (R Z7284 u47 47) u108 108),Z3327,Z3327⟩,Z4614⟩⟩,⟨⟨⟨Z175,(R Z4821 u78 78),Z175,Z175⟩,⟨Z1349,Z5552,Z1349,Z1349⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6798,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3691,(R Z7481 u108 108),Z3691,Z3691⟩⟩,⟨⟨Z514,Z4977,Z514,Z514⟩,⟨Z1706,Z5978,Z1706,Z1706⟩,⟨(R u53 Z2761 53),(R Z6962 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨(R Z4002 u78 78),(R (R Z7778 u46 46) u95 95),(R Z4002 u78 78),(R Z4002 u78 78)⟩⟩,⟨⟨Z707,(R Z5141 u86 86),Z707,Z707⟩,⟨(R Z1949 u46 46),Z6286,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2981 121),(R (R Z7142 u47 47) u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4252 u87 87)⟩,⟨⟨Z940,Z5329,Z940,Z940⟩,⟨(R (R u106 Z2185 106) u108 108),Z6622,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3385,Z7347,Z3385,Z3385⟩,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1069 117),Z5401,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u60 Z2248 60),Z6718,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3489,(R (R Z7389 u47 47) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z280 u72 72) u78 78) u86 86),(R Z4887 u78 78),(R (R (R Z280 u72 72) u78 78) u86 86),(R (R (R Z280 u72 72) u78 78) u86 86)⟩,⟨Z1490,Z5678,Z1490,Z1490⟩,⟨Z2634,(R (R Z6852 u46 46) u95 95),Z2634,Z2634⟩,⟨Z3780,(R Z7584 u46 46),Z3780,Z3780⟩⟩,⟨⟨(R u4 Z561 4),Z5040,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1796,Z6050,Z1796,Z1796⟩,⟨(R u117 Z2846 117),Z7043,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z4076,(R Z7835 u108 108),Z4076,Z4076⟩⟩,⟨⟨Z753,(R Z5196 u87 87),Z753,Z753⟩,⟨Z1984,(R Z6366 u95 95),Z1984,Z1984⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7195,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4778 u78 78) u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u57 Z1245 57),(R Z5453 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2436,Z6754,Z2436,Z2436⟩,⟨Z3575,Z7438,Z3575,Z3575⟩⟩,⟨⟨(R u4 Z341 4),(R Z4920 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1520,Z5732,Z1520,Z1520⟩,⟨(R u53 Z2724 53),(R Z6897 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3840,Z7695,Z3840,Z3840⟩⟩,⟨⟨(R u45 Z609 45),(R (R Z5073 u86 86) u91 91),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u4 Z1833 4),Z6172,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R u57 Z2929 57) u61 61),Z7072,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,(R Z4144 u86 86)⟩,⟨⟨(R Z784 u32 32),(R Z5230 u87 87),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2030,(R Z6498 u95 95),Z2030,Z2030⟩,⟨(R Z3258 u128 128),(R Z7244 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩,Z4506⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4802 u78 78) u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1317,Z5521,Z1317,Z1317⟩,⟨(R u64 Z2474 64),Z6780,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3644,(R (R Z7457 u46 46) u95 95),Z3644,Z3644⟩⟩,⟨⟨Z440,Z4950,Z440,Z440⟩,⟨(R Z1574 u32 32),Z5845,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u117 Z2744 117),(R Z6929 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3885,(R Z7739 u95 95),Z3885,Z3885⟩⟩,⟨⟨Z658,(R Z5104 u86 86),Z658,Z658⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6238,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u121 Z2945 121),(R Z7123 u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4208 u87 87)⟩,⟨⟨Z882,(R Z5301 u87 87),Z882,Z882⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6558 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3339,(R Z7298 u95 95),Z3339,Z3339⟩,Z4650⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4840 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1365,Z5566,Z1365,Z1365⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6813 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3719,(R Z7496 u108 108),Z3719,Z3719⟩⟩,⟨⟨Z520,Z4995,Z520,Z520⟩,⟨(R Z1738 u42 42),(R Z5994 u95 95),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6983 u95 95),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨(R Z4026 u78 78),(R (R Z7784 u47 47) u95 95),(R Z4026 u78 78),(R Z4026 u78 78)⟩⟩,⟨⟨Z713,(R Z5158 u86 86),Z713,Z713⟩,⟨Z1955,Z6310,Z1955,Z1955⟩,⟨(R u60 (R u57 Z3001 57) 60),(R (R Z7164 u47 47) u108 108),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩,Z4260⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5338,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2189,Z6646,Z2189,Z2189⟩,⟨Z3417,(R Z7353 u95 95),Z3417,Z3417⟩,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4759 u78 78) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1098 u24 24),Z5417,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R Z6727 u46 46),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3505,Z7401,Z3505,Z3505⟩⟩,⟨⟨Z296,(R Z4896 u78 78),Z296,Z296⟩,⟨Z1498,Z5691,Z1498,Z1498⟩,⟨Z2660,(R Z6869 u108 108),Z2660,Z2660⟩,⟨Z3791,(R Z7598 u95 95),Z3791,Z3791⟩⟩,⟨⟨(R u68 Z574 68),Z5046,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1808,(R Z6082 u108 108),Z1808,Z1808⟩,⟨(R u120 (R u88 Z2901 88) 120),Z7051,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩,⟨Z4097,(R (R Z7846 u47 47) u108 108),Z4097,Z4097⟩⟩,⟨⟨(R Z757 u95 95),(R Z5207 u87 87),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z2004,(R Z6382 u108 108),Z2004,Z2004⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7199 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4784 u78 78) u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1271 121),(R Z5463 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2446,Z6762,Z2446,Z2446⟩,⟨Z3591,Z7442,Z3591,Z3591⟩⟩,⟨⟨Z387,(R Z4925 u87 87),Z387,Z387⟩,⟨(R u96 Z1539 96),Z5745,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u53 Z2729 53),Z6906,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3861,(R Z7703 u95 95),Z3861,Z3861⟩⟩,⟨⟨Z637,(R Z5079 u86 86),Z637,Z637⟩,⟨(R u4 Z1838 4),Z6182,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2933 121),(R Z7078 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4164 u86 86)⟩,⟨⟨(R (R Z806 u72 72) u78 78),(R Z5251 u87 87),(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨Z2058,(R Z6518 u46 46),Z2058,Z2058⟩,⟨(R Z3263 u95 95),(R Z7254 u47 47),(R Z3263 u95 95),(R Z3263 u95 95)⟩,Z4528⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4808 u78 78) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1335,Z5527,Z1335,Z1335⟩,⟨Z2495,Z6787,Z2495,Z2495⟩,⟨Z3671,Z7468,Z3671,Z3671⟩⟩,⟨⟨(R Z464 u42 42),(R Z4957 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5862,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u117 Z2749 117),(R Z6937 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3892,(R Z7754 u108 108),Z3892,Z3892⟩⟩,⟨⟨Z666,(R Z5110 u86 86),Z666,Z666⟩,⟨(R u117 Z1909 117),Z6262,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7128 u95 95),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩,(R Z4228 u87 87)⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5312 u87 87),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u106 Z2169 106),(R (R Z6588 u46 46) u95 95),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3355,(R Z7304 u47 47),Z3355,Z3355⟩,Z4668⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4848 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1415 u32 32),Z5572,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2576,(R Z6830 u95 95),Z2576,Z2576⟩,⟨Z3727,(R Z7522 u95 95),Z3727,Z3727⟩⟩,⟨⟨(R Z540 u91 91),Z5001,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u106 Z1746 106),(R Z6010 u108 108),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2787 117),Z6990,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨(R Z4042 u78 78),(R (R (R Z7791 u46 46) u47 47) u95 95),(R Z4042 u78 78),(R Z4042 u78 78)⟩⟩,⟨⟨Z722,(R Z5164 u86 86),Z722,Z722⟩,⟨Z1963,Z6318,Z1963,Z1963⟩,⟨(R u57 Z3011 57),Z7175,(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4294⟩,⟨⟨(R u4 Z978 4),Z5356,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2215 u47 47),(R Z6664 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3427,(R Z7358 u46 46),Z3427,Z3427⟩,(R (R Z4734 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4767 u78 78) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1146,(R Z5424 u91 91),Z1146,Z1146⟩,⟨(R u106 Z2386 106),Z6737,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3538,Z7412,Z3538,Z3538⟩⟩,⟨⟨Z304,(R Z4905 u86 86),Z304,Z304⟩,⟨Z1506,Z5700,Z1506,Z1506⟩,⟨Z2666,(R Z6876 u108 108),Z2666,Z2666⟩,⟨Z3808,(R Z7603 u95 95),Z3808,Z3808⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5057 u86 86) u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1816,Z6109,Z1816,Z1816⟩,⟨(R u57 Z2917 57),Z7058,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4118⟩,⟨⟨Z762,(R (R Z5215 u87 87) u91 91),Z762,Z762⟩,⟨Z2012,Z6418,Z2012,Z2012⟩,⟨(R (R Z3183 u46 46) u61 61),Z7217,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩,Z4394⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4790 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1288,(R Z5488 u91 91),Z1288,Z1288⟩,⟨(R Z2450 u109 109),Z6768,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3596,Z7447,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z398 1),(R Z4931 u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1566,Z5801,Z1566,Z1566⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6913 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3875,(R Z7728 u46 46),Z3875,Z3875⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z5087 u86 86),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u68 Z1857 68),Z6206,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2937 121),Z7096,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4184 u86 86)⟩,⟨⟨(R u65 Z845 65),(R Z5259 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u120 Z2068 120),Z6538,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R (R Z7262 u47 47) u95 95),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩,Z4596⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4815 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1339,Z5535,Z1339,Z1339⟩,⟨(R (R Z2505 u108 108) u128 128),Z6791,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3683,(R Z7475 u46 46),Z3683,Z3683⟩⟩,⟨⟨(R u106 Z482 106),Z4967,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u65 Z1692 65),Z5962,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2753,(R Z6943 u47 47),Z2753,Z2753⟩,⟨(R Z3988 u78 78),(R (R Z7760 u47 47) u108 108),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩,⟨⟨(R Z677 u46 46),(R Z5131 u86 86),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1931,(R Z6278 u46 46),Z1931,Z1931⟩,⟨(R u121 Z2977 121),Z7135,(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4246 u87 87)⟩,⟨⟨Z917,(R Z5320 u91 91),Z917,Z917⟩,⟨(R u106 Z2181 106),Z6606,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3375,(R Z7323 u95 95),Z3375,Z3375⟩,Z4676⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4857 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1450,Z5580,Z1450,Z1450⟩,⟨Z2598,(R Z6839 u95 95),Z2598,Z2598⟩,⟨Z3737,(R Z7549 u47 47),Z3737,Z3737⟩⟩,⟨⟨(R Z545 u91 91),Z5007,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1761,Z6022,Z1761,Z1761⟩,⟨(R u53 Z2820 53),(R (R Z7005 u46 46) u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨(R Z4048 u78 78),(R Z7803 u108 108),(R Z4048 u78 78),(R Z4048 u78 78)⟩⟩,⟨⟨Z736,(R Z5177 u86 86),Z736,Z736⟩,⟨Z1969,(R Z6334 u46 46),Z1969,Z1969⟩,⟨(R u57 Z3015 57),(R Z7183 u108 108),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4314 u91 91)⟩,⟨⟨(R u4 Z990 4),Z5362,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2233,(R (R Z6680 u47 47) u108 108),Z2233,Z2233⟩,⟨Z3458,(R (R Z7365 u95 95) u108 108),Z3458,Z3458⟩,(R Z4742 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4750 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1033 53),Z5385,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z2239 u108 108),Z6713,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3472,(R Z7384 u46 46),Z3472,Z3472⟩⟩,⟨⟨Z250,(R Z4875 u78 78),Z250,Z250⟩,⟨(R Z1473 u61 61),Z5662,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2609,Z6846,Z2609,Z2609⟩,⟨Z3763,(R Z7579 u95 95),Z3763,Z3763⟩⟩,⟨⟨(R u4 Z555 4),Z5028,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1789,Z6042,Z1789,Z1789⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7038,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨(R Z4064 u91 91),(R (R Z7827 u46 46) u47 47),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨Z746,(R Z5186 u86 86),Z746,Z746⟩,⟨Z1975,Z6350,Z1975,Z1975⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7191,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩,(R Z4336 u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4773 u78 78) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,(R Z5445 u91 91),Z1235,Z1235⟩,⟨Z2433,(R Z6745 u47 47),Z2433,Z2433⟩,⟨Z3566,Z7421,Z3566,Z3566⟩⟩,⟨⟨(R (R Z332 u72 72) u87 87),(R Z4914 u86 86),(R (R Z332 u72 72) u87 87),(R (R Z332 u72 72) u87 87)⟩,⟨Z1517,Z5720,Z1517,Z1517⟩,⟨(R u120 Z2698 120),Z6890,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3835,(R Z7692 u108 108),Z3835,Z3835⟩⟩,⟨⟨(R u45 Z603 45),(R (R Z5067 u86 86) u87 87),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨(R u4 Z1827 4),Z6146,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2926 57),Z7066,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4130 u86 86) u91 91)⟩,⟨⟨(R Z781 u32 32),(R Z5224 u87 87),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z2026,Z6442,Z2026,Z2026⟩,⟨Z3211,Z7238,Z3211,Z3211⟩,Z4472⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4798 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1310,(R Z5501 u91 91),Z1310,Z1310⟩,⟨(R u64 Z2471 64),(R Z6776 u47 47),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3635,(R Z7454 u95 95),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z427 65),Z4943,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1571,Z5816,Z1571,Z1571⟩,⟨(R u117 Z2741 117),(R Z6923 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3882,(R (R Z7736 u95 95) u108 108),Z3882,Z3882⟩⟩,⟨⟨Z654,(R (R Z5100 u86 86) u91 91),Z654,Z654⟩,⟨(R u53 Z1874 53),Z6226,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2942 121),Z7118,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4196 u87 87) u91 91)⟩,⟨⟨Z864,(R Z5296 u87 87),Z864,Z864⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z6552 u108 108),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨Z3331,Z7294,Z3331,Z3331⟩,Z4615⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4824 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1358,Z5554,Z1358,Z1358⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6801 u108 108),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3692,(R (R Z7483 u46 46) u47 47),Z3692,Z3692⟩⟩,⟨⟨Z515,Z4978,Z515,Z515⟩,⟨Z1712,Z5986,Z1712,Z1712⟩,⟨(R u53 Z2762 53),Z6964,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨(R Z4008 u78 78),(R (R Z7779 u47 47) u95 95),(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩,⟨⟨Z708,(R Z5142 u86 86),Z708,Z708⟩,⟨Z1951,Z6294,Z1951,Z1951⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7143 u95 95),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,(R Z4254 u91 91)⟩,⟨⟨Z941,Z5331,Z941,Z941⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6634 u108 108),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3390,(R Z7348 u108 108),Z3390,Z3390⟩,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4754 u78 78) u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1070 u86 86) u87 87),Z5402,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2264 u42 42),Z6721,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3493,(R Z7390 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z281,(R Z4888 u78 78),Z281,Z281⟩,⟨(R Z1495 u95 95),Z5679,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2635,(R (R Z6853 u47 47) u95 95),Z2635,Z2635⟩,⟨Z3786,Z7586,Z3786,Z3786⟩⟩,⟨⟨(R u4 Z563 4),Z5041,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1799,Z6062,Z1799,Z1799⟩,⟨(R u120 (R u88 Z2892 88) 120),(R Z7044 u95 95),(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩,⟨Z4080,(R (R Z7837 u46 46) u47 47),Z4080,Z4080⟩⟩,⟨⟨(R Z754 u95 95),(R Z5199 u87 87),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1998 u47 47),Z6370,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7196,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4779 u78 78) u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u57 Z1248 57),(R Z5455 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2437,(R Z6755 u95 95),Z2437,Z2437⟩,⟨Z3577,(R Z7439 u108 108),Z3577,Z3577⟩⟩,⟨⟨(R u4 Z345 4),(R Z4921 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1527 96),Z5736,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u53 Z2725 53),Z6901,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3854,(R Z7699 u95 95),Z3854,Z3854⟩⟩,⟨⟨(R u45 Z615 45),(R Z5074 u86 86),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u4 Z1834 4),Z6174,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2930 121),(R Z7073 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4148 u86 86)⟩,⟨⟨(R u96 Z790 96),(R Z5233 u87 87),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z2032,Z6502,Z2032,Z2032⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z7245 u47 47),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩,Z4508⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4804 u78 78) u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1320,Z5523,Z1320,Z1320⟩,⟨Z2482,Z6782,Z2482,Z2482⟩,⟨Z3647,(R (R Z7458 u47 47) u95 95),Z3647,Z3647⟩⟩,⟨⟨Z452,Z4951,Z452,Z452⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5846,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u117 Z2745 117),Z6933,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3886,(R Z7743 u108 108),Z3886,Z3886⟩⟩,⟨⟨Z660,(R Z5106 u86 86),Z660,Z660⟩,⟨(R u117 Z1900 117),Z6242,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2946,(R Z7124 u46 46),Z2946,Z2946⟩,(R Z4212 u87 87)⟩,⟨⟨Z885,(R Z5302 u87 87),Z885,Z885⟩,⟨(R u121 Z2123 121),(R Z6570 u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3341,Z7301,Z3341,Z3341⟩,Z4652⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4842 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1367,Z5567,Z1367,Z1367⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6814 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3721,Z7499,Z3721,Z3721⟩⟩,⟨⟨Z523,Z4996,Z523,Z523⟩,⟨Z1739,Z5998,Z1739,Z1739⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6985,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨(R Z4028 u78 78),(R (R (R Z7787 u46 46) u95 95) u108 108),(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩,⟨⟨Z716,(R Z5159 u86 86),Z716,Z716⟩,⟨Z1957,Z6312,Z1957,Z1957⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7165 u108 108),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩,Z4266⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u91 91),Z5339,(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨Z2198,(R Z6654 u108 108),Z2198,Z2198⟩,⟨Z3422,Z7354,Z3422,Z3422⟩,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4761 u78 78) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1100 u24 24),(R Z5419 u91 91),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6732,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3527,(R Z7402 u95 95),Z3527,Z3527⟩⟩,⟨⟨Z301,(R Z4897 u78 78),Z301,Z301⟩,⟨(R Z1499 u95 95),Z5692,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2661,(R Z6870 u46 46),Z2661,Z2661⟩,⟨Z3801,(R Z7599 u95 95),Z3801,Z3801⟩⟩,⟨⟨(R u68 Z577 68),Z5049,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1813,(R Z6086 u46 46),Z1813,Z1813⟩,⟨(R u120 (R u88 Z2904 88) 120),Z7053,(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩,Z4104⟩,⟨⟨Z758,(R (R Z5208 u87 87) u91 91),Z758,Z758⟩,⟨Z2005,Z6394,Z2005,Z2005⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7200,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,Z4374⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4785 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1279 121),(R Z5474 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2447,Z6764,Z2447,Z2447⟩,⟨Z3593,(R Z7444 u95 95),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z389 1),(R Z4926 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1551 u78 78) u86 86),Z5752,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u53 Z2731 53),Z6907,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3866,(R Z7718 u108 108),Z3866,Z3866⟩⟩,⟨⟨Z639,(R Z5081 u86 86),Z639,Z639⟩,⟨(R u68 Z1848 68),Z6190,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2934 121),(R Z7079 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4166 u86 86)⟩,⟨⟨(R u1 Z814 1),(R Z5253 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u120 Z2059 120),(R Z6522 u47 47),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z7259 u95 95),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩,Z4536⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4811 u78 78) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1336,Z5530,Z1336,Z1336⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6788 u108 108),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3675,(R Z7469 u108 108),Z3675,Z3675⟩⟩,⟨⟨(R Z465 u42 42),(R Z4959 u91 91),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5868,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u117 Z2750 117),Z6940,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨(R Z3976 u78 78),(R Z7755 u46 46),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩,⟨⟨Z669,(R Z5113 u86 86),Z669,Z669⟩,⟨(R u117 Z1913 117),Z6266,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2951 57),(R Z7132 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4230 u87 87)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5313 u91 91),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u106 Z2171 106),(R (R Z6590 u47 47) u95 95),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3359,Z7305,Z3359,Z3359⟩,Z4670⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4850 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1432 96),Z5575,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2581,(R Z6834 u108 108),Z2581,Z2581⟩,⟨Z3729,(R Z7526 u108 108),Z3729,Z3729⟩⟩,⟨⟨Z541,Z5003,Z541,Z541⟩,⟨(R u106 Z1749 106),(R Z6014 u46 46),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2817 53),(R Z6992 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R Z4043 u78 78),(R (R Z7792 u46 46) u95 95),(R Z4043 u78 78),(R Z4043 u78 78)⟩⟩,⟨⟨(R Z731 u47 47),(R Z5172 u86 86),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1965,Z6322,Z1965,Z1965⟩,⟨(R u57 Z3012 57),Z7177,(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4306⟩,⟨⟨(R u4 Z980 4),Z5357,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2226,Z6666,Z2226,Z2226⟩,⟨Z3428,(R Z7359 u47 47),Z3428,Z3428⟩,(R (R Z4736 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4768 u78 78) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1149,(R Z5426 u91 91),Z1149,Z1149⟩,⟨Z2388,Z6738,Z2388,Z2388⟩,⟨Z3539,Z7413,Z3539,Z3539⟩⟩,⟨⟨Z307,(R Z4907 u86 86),Z307,Z307⟩,⟨Z1507,Z5701,Z1507,Z1507⟩,⟨(R u60 Z2668 60),(R (R Z6878 u46 46) u47 47),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3809,(R Z7618 u108 108),Z3809,Z3809⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5058 u86 86) u87 87) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1817,Z6110,Z1817,Z1817⟩,⟨(R u57 Z2918 57),(R Z7059 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4120⟩,⟨⟨Z771,(R (R Z5217 u87 87) u91 91),Z771,Z771⟩,⟨Z2016,Z6422,Z2016,Z2016⟩,⟨(R Z3205 u128 128),(R Z7218 u95 95),(R Z3205 u128 128),(R Z3205 u128 128)⟩,Z4398⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4792 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1299,(R Z5492 u91 91),Z1299,Z1299⟩,⟨(R Z2451 u109 109),Z6769,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3608,(R Z7448 u108 108),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z415 65),(R Z4932 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1567,Z5805,Z1567,Z1567⟩,⟨(R u117 Z2737 117),(R Z6914 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3876,(R Z7730 u47 47),Z3876,Z3876⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5088 u86 86) u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u68 Z1860 68),Z6210,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2938 121),Z7097,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4186 u86 86)⟩,⟨⟨(R u65 Z849 65),(R Z5266 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u120 Z2070 120),Z6542,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u64 (R (R Z3288 u32 32) u56 56) 64),(R Z7263 u95 95),(R u64 (R (R Z3288 u32 32) u56 56) 64),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩,Z4600⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4817 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1340,Z5537,Z1340,Z1340⟩,⟨(R (R Z2506 u108 108) u128 128),Z6795,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3684,(R Z7476 u47 47),Z3684,Z3684⟩⟩,⟨⟨(R Z487 u78 78),Z4968,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u65 Z1698 65),Z5966,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2758 53),Z6944,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨(R (R Z3992 u78 78) u91 91),(R Z7761 u108 108),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨(R Z678 u46 46),(R Z5136 u86 86),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1937,(R Z6280 u46 46),Z1937,Z1937⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7139 u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R Z4247 u87 87)⟩,⟨⟨Z922,(R Z5325 u91 91),Z922,Z922⟩,⟨(R u106 Z2182 106),(R Z6610 u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3380,(R Z7327 u108 108),Z3380,Z3380⟩,Z4686⟩⟩,⟨⟨⟨Z225,(R Z4858 u78 78),Z225,Z225⟩,⟨(R Z1469 u61 61),Z5586,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2601,Z6842,Z2601,Z2601⟩,⟨Z3738,(R Z7554 u47 47),Z3738,Z3738⟩⟩,⟨⟨Z546,Z5010,Z546,Z546⟩,⟨Z1765,Z6033,Z1765,Z1765⟩,⟨(R u53 Z2821 53),(R (R Z7006 u47 47) u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R Z4052 u86 86),Z7806,(R Z4052 u86 86),(R Z4052 u86 86)⟩⟩,⟨⟨Z738,(R Z5178 u86 86),Z738,Z738⟩,⟨Z1970,(R Z6336 u46 46),Z1970,Z1970⟩,⟨(R u121 Z3036 121),(R Z7184 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R Z4316 u91 91)⟩,⟨⟨Z1023,Z5364,Z1023,Z1023⟩,⟨Z2234,(R Z6682 u108 108),Z2234,Z2234⟩,⟨Z3467,(R (R Z7366 u46 46) u95 95),Z3467,Z3467⟩,(R Z4744 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25095 ok25095)
