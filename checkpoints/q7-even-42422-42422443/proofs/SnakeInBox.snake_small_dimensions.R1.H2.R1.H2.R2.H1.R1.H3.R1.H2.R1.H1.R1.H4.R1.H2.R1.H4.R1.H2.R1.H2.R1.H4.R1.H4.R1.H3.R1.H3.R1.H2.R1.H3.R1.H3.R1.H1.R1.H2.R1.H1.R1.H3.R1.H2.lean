import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s22783 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8486529193584326639668) (lf 90117) (lf 90117)) (node (lf 792728653582860428) (lf 124806381305888) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 139103322218715) (lf 855768595756744730) (lf 139103322218715) (lf 139103322218715)) (lf 3457327)) (node (node (lf 13624254603) (lf 8412697184591615311930) (lf 13624254603) (lf 13624254603)) (node (lf 105015911211163) (lf 16845930564) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407277777095) (lf 936838887815741476) (lf 131407277777095) (lf 131407277777095)) (lf 3252619)) (node (node (lf 2214797335) (lf 1117012562409111636) (lf 2214797335) (lf 2214797335)) (node (lf 5973352521) (lf 7674521152677973508110) (lf 5973352521) (lf 5973352521)) (node (lf 892973) (lf 8191345275000580702288) (lf 892973) (lf 892973)) (lf 16912523388)) (node (node (lf 55528894308389) (lf 1022395190134030348) (lf 55528894308389) (lf 55528894308389)) (node (lf 122609976631447) (lf 90169885884436) (lf 122609976631447) (lf 122609976631447)) (lf 2039929) (lf 11543412780))) (node (node (node (lf 1597587) (lf 1116994970222805046) (lf 1597587) (lf 1597587)) (node (lf 11879686289) (lf 1022424878559035428) (lf 11879686289) (lf 11879686289)) (node (lf 123710025195735) (lf 8191291202118238208026) (lf 123710025195735) (lf 123710025195735)) (lf 3506491)) (node (node (lf 9597698182) (lf 15033172052) (lf 9597698182) (lf 9597698182)) (node (lf 69823216705591) (lf 1044959922616074328) (lf 69823216705591) (lf 69823216705591)) (node (lf 108807456308923179341512744) (lf 127554489745446) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 837764092583575559)) (node (node (lf 6107389979) (lf 1117024657037197396) (lf 6107389979) (lf 6107389979)) (node (lf 14698504331) (lf 855761998686978062) (lf 14698504331) (lf 14698504331)) (lf 139654084813030) (lf 1026938369496236039)) (node (node (lf 6912663591) (lf 124804099473422) (lf 6912663591) (lf 6912663591)) (node (lf 66526963769429) (lf 693636810013884438) (lf 66526963769429) (lf 66526963769429)) (lf 2072701) (lf 9298140892434703007788))) (node (node (node (lf 1171591) (lf 1026940568519524406) (lf 1171591) (lf 1171591)) (node (lf 33538661720085) (lf 1130525563401519142) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332689952801) (lf 120952453562400) (lf 53332689952801) (lf 53332689952801)) (lf 3408215)) (node (node (lf 14027202705) (lf 131956025983066) (lf 14027202705) (lf 14027202705)) (node (lf 1507504) (lf 81373255860236) (lf 1507504) (lf 1507504)) (node (lf 8855486620552901755048) (lf 120958627840056) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 1080962875541815348)) (node (node (lf 14765211788) (lf 9371954915616207143002) (lf 14765211788) (lf 14765211788)) (node (lf 132506252353737) (lf 999877188910546958) (lf 132506252353737) (lf 132506252353737)) (lf 1085498367919587504) (lf 1135032459349426276)) (node (node (lf 7046832169) (lf 1022425976996937748) (lf 7046832169) (lf 7046832169)) (node (lf 1117015867454570648) (lf 1044917583901622294) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1148555360443547838) (lf 102266661453876))) (node (node (node (lf 1253509) (lf 131953878499386) (lf 1253509) (lf 1253509)) (node (lf 11511025036863824265240) (lf 1044959920468590648) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1892579) (lf 999920069864292384) (lf 1892579) (lf 1892579)) (lf 3424615)) (node (node (lf 10182836929063844724740) (lf 136355548954736) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12027664485213765386246) (lf 107761535320076) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1958091) (lf 118760007204926) (lf 1958091) (lf 1958091)) (lf 1026922978548154426)) (node (node (lf 6375563279) (lf 9372063005305799114848) (lf 6375563279) (lf 6375563279)) (node (lf 48933972254741) (lf 120955809267726) (lf 48933972254741) (lf 48933972254741)) (lf 1024121) (lf 8264952087519248678956)) (node (node (lf 12550774955) (lf 1022438071759241238) (lf 12550774955) (lf 12550774955)) (node (lf 9224371956933029675210) (lf 8117423158830949711894) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195157) (lf 981883680853753908)))) (node (node (node (node (lf 548883) (lf 9371972909123995729972) (lf 548883) (lf 548883)) (node (lf 1062944631225090188) (lf 124807857881120) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 138553499295962) (lf 999883785980084250) (lf 138553499295962) (lf 138553499295962)) (lf 3408183)) (node (node (lf 11476885643) (lf 9371954898024021098554) (lf 11476885643) (lf 11476885643)) (node (lf 1126002723126591642) (lf 1022439174492110918) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 135805189808295) (lf 118758262374436) (lf 135805189808295) (lf 135805189808295)) (lf 3375485)) (node (node (lf 3825410069) (lf 1080987063388209236) (lf 3825410069) (lf 3825410069)) (node (lf 14027399367) (lf 8559964868217642598414) (lf 14027399367) (lf 14027399367)) (node (lf 16980484325) (lf 8191345279398627213400) (lf 16980484325) (lf 16980484325)) (lf 117653516222471)) (node (node (lf 88255274414894044227608580) (lf 1022413881831981068) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 135804116066455) (lf 101165002326036) (lf 135804116066455) (lf 135804116066455)) (lf 136905775456441) (lf 136350985551916))) (node (node (node (lf 172037) (lf 14362001462) (lf 172037) (lf 172037)) (node (lf 16174686353) (lf 15235055652) (lf 16174686353) (lf 16174686353)) (node (lf 1144037465621479638) (lf 120956614574106) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3277117)) (node (node (lf 5435957263) (lf 16912449620) (lf 5435957263) (lf 5435957263)) (node (lf 516151) (lf 1044959922884509788) (lf 516151) (lf 516151)) (node (lf 136904835916005) (lf 107763951239216) (lf 136904835916005) (lf 136904835916005)) (lf 1026915282100977708)) (node (node (lf 14698111115) (lf 1144050653250650196) (lf 14698111115) (lf 14698111115)) (node (lf 5436383245) (lf 990869989521358862) (lf 5436383245) (lf 5436383245)) (lf 13577312605488510992432) (lf 1144031962157006934)) (node (node (lf 1035920284480454790) (lf 1130525561790906382) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 103972048106303450790821912) (lf 8117261029244364079126) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 16980590812) (lf 9298185928430976794668))) (node (node (node (lf 598023) (lf 1144039658134208566) (lf 598023) (lf 598023)) (node (lf 101716973625493) (lf 124806381404208) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287299617) (lf 990896377800671264) (lf 53332287299617) (lf 53332287299617)) (lf 3227993)) (node (node (lf 1812111379) (lf 125359358771296) (lf 1812111379) (lf 1812111379)) (node (lf 14161584323) (lf 76969840738316) (lf 14161584323) (lf 14161584323)) (node (lf 893003) (lf 13153894460) (lf 893003) (lf 893003)) (lf 102263641554998)) (node (node (lf 4228128795) (lf 9371972930014716657754) (lf 4228128795) (lf 4228128795)) (node (lf 131955422724240) (lf 8191210130727875624974) (lf 131955422724240) (lf 131955422724240)) (lf 1085497268139327664) (lf 1080990363332509798)) (node (node (lf 12416524455) (lf 1044959918052671508) (lf 12416524455) (lf 12416524455)) (node (lf 1794139) (lf 90170020102166) (lf 1794139) (lf 1794139)) (lf 3514795) (lf 8264979113515059462196))) (node (node (node (lf 1384593) (lf 1008908577555513402) (lf 1384593) (lf 1384593)) (node (lf 12416622745) (lf 124807723647036) (lf 12416622745) (lf 12416622745)) (node (lf 57731139018789) (lf 15570108448) (lf 57731139018789) (lf 57731139018789)) (lf 3309929)) (node (node (lf 12147957909) (lf 139654620758136) (lf 12147957909) (lf 12147957909)) (node (lf 963880284776317062) (lf 120955675049996) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056363) (lf 7969930296323065118788) (lf 2056363) (lf 2056363)) (lf 1116994971095728186)) (node (node (lf 6375858199) (lf 9298240002412830916708) (lf 6375858199) (lf 6375858199)) (node (lf 52232775720983) (lf 675621310113693716) (lf 52232775720983) (lf 52232775720983)) (lf 1024101) (lf 9371756731943835041836)) (node (node (lf 1417261) (lf 16845553686) (lf 1417261) (lf 1417261)) (node (lf 9224371956382669815962) (lf 108861718052886) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162391) (lf 1080962874132299828)))) (node (node (node (node (lf 1138823) (lf 9150666023434607001652) (lf 1138823) (lf 1138823)) (node (lf 4228259855) (lf 124809468690464) (lf 4228259855) (lf 4228259855)) (node (lf 6510338139) (lf 96767358402586) (lf 6510338139) (lf 6510338139)) (lf 3178809)) (node (node (lf 9887652990688889487364) (lf 9371972912422530613306) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 68723570860077) (lf 1022435876628267088) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870067985174806694) (lf 96768163708966) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408255)) (node (node (lf 5973155865) (lf 1080989262411497556) (lf 5973155865) (lf 5973155865)) (node (lf 14564270277) (lf 7231817309306648477710) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 127558113624156) (lf 1957999) (lf 1957999)) (lf 125351037140999)) (node (node (lf 125905692598437) (lf 1022431474018287628) (lf 125905692598437) (lf 125905692598437)) (node (lf 9076770979996205891734) (lf 108861583835156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905708339384) (lf 1008900880974118956))) (node (node (node (lf 1220741) (lf 16643981366) (lf 1220741) (lf 1220741)) (node (lf 12148170899) (lf 124805710315558) (lf 12148170899) (lf 12148170899)) (node (lf 139653010940118) (lf 999890383049900064) (lf 139653010940118) (lf 139653010940118)) (lf 3260741)) (node (node (lf 3288604689) (lf 125358687682646) (lf 3288604689) (lf 3288604689)) (node (lf 17114325179) (lf 16846143582) (lf 17114325179) (lf 17114325179)) (node (lf 132506789388489) (lf 120958090969136) (lf 132506789388489) (lf 132506789388489)) (lf 1116987274514333740)) (node (node (lf 981886983751221386) (lf 9298167937122211463254) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12249052440094292082700) (lf 90169483231246) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 132507192074449) (lf 1035953267547095140)) (node (node (lf 2751782949) (lf 1022399588717477908) (lf 2751782949) (lf 2751782949)) (node (lf 136904298930391) (lf 828744798566613014) (lf 136904298930391) (lf 136904298930391)) (lf 210015244501054) (lf 9372062976718496792620))) (node (node (node (lf 598041) (lf 1135043453861691446) (lf 598041) (lf 598041)) (node (lf 99517749035156) (lf 1130525564072607792) (lf 99517749035156) (lf 99517749035156)) (node (lf 123710025212113) (lf 936856480001851424) (lf 123710025212113) (lf 123710025212113)) (lf 3440987)) (node (node (lf 14161191059) (lf 126459138850916) (lf 14161191059) (lf 14161191059)) (node (lf 8338874188302428700867) (lf 7674584201973245181964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545496010794) (lf 14496235580) (lf 1630363545496010794) (lf 1630363545496010794)) (lf 126452897726518)) (node (node (lf 6375612439) (lf 9298276025712291807322) (lf 6375612439) (lf 6375612439)) (node (lf 14698602707) (lf 108861181181966) (lf 14698602707) (lf 14698602707)) (lf 2023603) (lf 1144040758115811430)) (node (node (lf 15637749925) (lf 124804636344342) (lf 15637749925) (lf 15637749925)) (node (lf 1558296054712582170) (lf 8191183113528157863958) (lf 1558296054712582170) (lf 1558296054712582170)) (lf 3211529) (lf 9371783757939645825076))) (node (node (node (lf 1646761) (lf 1135009369000935482) (lf 1646761) (lf 1646761)) (node (lf 1116994424494424216) (lf 1859644) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1062977070778040516) (lf 6789194542823244169252) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3506539)) (node (node (lf 84023517546404981246148614) (lf 1026938369496236116) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1646665) (lf 7674512145478718750734) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 8560262135479863541828) (lf 7584194661) (lf 7584194661)) (lf 14630838362)) (node (node (lf 1297089471455625232) (lf 9372081021903331885156) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1540282755446259734) (lf 82473304375316) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 827445) (lf 1144008871808253996)) (node (node (lf 26941055082509) (lf 1022421579353014298) (lf 26941055082509) (lf 26941055082509)) (node (lf 68725987057755) (lf 114359276273686) (lf 68725987057755) (lf 68725987057755)) (lf 3277089) (lf 8265105214304626065460)))) (node (node (node (node (lf 1204363) (lf 102260219002934) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 1022408385884373028) (lf 1450033) (lf 1450033)) (node (lf 69825364451415) (lf 10335256602) (lf 69825364451415) (lf 69825364451415)) (lf 3309881)) (node (node (lf 139279) (lf 9372062984415078187066) (lf 139279) (lf 139279)) (node (lf 1423205656064065580) (lf 15235416144) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 66528037642343) (lf 104464745218086) (lf 66528037642343) (lf 66528037642343)) (lf 3539327)) (node (node (lf 12416393365) (lf 1080990361923141716) (lf 12416393365) (lf 12416393365)) (node (lf 15638143177) (lf 84671925010446) (lf 15638143177) (lf 15638143177)) (lf 1040495) (lf 136348502523988)) (node (node (lf 8412526037914533249156) (lf 16845471756) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 53332287348821) (lf 120956211920916) (lf 53332287348821) (lf 53332287348821)) (lf 2072827) (lf 1144008871808499756))) (node (node (node (lf 122887) (lf 123151745450038) (lf 122887) (lf 122887)) (node (lf 1482805) (lf 1130512369261789222) (lf 1482805) (lf 1482805)) (node (lf 53332690051153) (lf 12348489760) (lf 53332690051153) (lf 53332690051153)) (lf 3375437)) (node (node (lf 11879456911) (lf 139652339056726) (lf 11879456911) (lf 11879456911)) (node (lf 12752191664) (lf 7674485122781442850828) (lf 12752191664) (lf 12752191664)) (node (lf 136905372803273) (lf 12348522552) (lf 136905372803273) (lf 136905372803273)) (lf 1008905281503756340)) (node (node (lf 14832279693) (lf 9372062999808240975958) (lf 14832279693) (lf 14832279693)) (node (lf 7583965257) (lf 7674674275065304383502) (lf 7583965257) (lf 7583965257)) (lf 132507057856689) (lf 1080989263955099748)) (node (node (lf 3288670245) (lf 1022413882368851988) (lf 3288670245) (lf 3288670245)) (node (lf 136904298930377) (lf 936831191234117654) (lf 136904298930377) (lf 136904298930377)) (lf 140204310257855) (lf 1008905279020384308))) (node (node (node (lf 1253511) (lf 117660227125306) (lf 1253511) (lf 1253511)) (node (lf 1396149973103861782) (lf 124806918275128) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 123709958095056) (lf 999913472794427424) (lf 123709958095056) (lf 123709958095056)) (lf 3318163)) (node (node (lf 12013756563) (lf 139653278580836) (lf 12013756563) (lf 12013756563)) (node (lf 109964384813188) (lf 101164465455116) (lf 109964384813188) (lf 109964384813188)) (node (lf 1941707) (lf 15570108476) (lf 1941707) (lf 1941707)) (lf 139646903238710)) (node (node (lf 1812127759) (lf 9371972933313251541088) (lf 1812127759) (lf 1812127759)) (node (lf 14698569875) (lf 114358739402766) (lf 14698569875) (lf 14698569875)) (lf 1859795) (lf 6862999537914772619308)) (node (node (lf 368683) (lf 1130500273559961622) (lf 368683) (lf 368683)) (node (lf 122610379350171) (lf 990874387568099350) (lf 122610379350171) (lf 122610379350171)) (lf 3195149) (lf 131953475846196))) (node (node (node (lf 1812045835) (lf 8855401027962940342330) (lf 1812045835) (lf 1812045835)) (node (lf 11584834534455803985946) (lf 15235268670) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1062975421309026468) (lf 7674674287159932289060) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408241)) (node (node (lf 117657945956486) (lf 1008926169741606996) (lf 117657945956486) (lf 117657945956486)) (node (lf 7047028807) (lf 675618013457858574) (lf 7047028807) (lf 7047028807)) (node (lf 893029) (lf 127556503011396) (lf 893029) (lf 893029)) (lf 16107217008)) (node (node (lf 11476967587) (lf 9372063008604333998182) (lf 11476967587) (lf 11476967587)) (node (lf 135804653084887) (lf 999880487445200916) (lf 135804653084887) (lf 135804653084887)) (lf 16712130775) (lf 8043618180232095678508)) (node (node (lf 97318390292621) (lf 15234973722) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510321749) (lf 8560289131788860375062) (lf 6510321749) (lf 6510321749)) (lf 3162407) (lf 9371927873127721943092))))) (node (node (node (node (node (lf 548869) (lf 8855464075059188760628) (lf 548869) (lf 548869)) (node (lf 1062946280693907620) (lf 124806918242336) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101305051) (lf 882790193923620890) (lf 15101305051) (lf 15101305051)) (lf 3522863)) (node (node (lf 10403045515) (lf 9298140900131284402234) (lf 10403045515) (lf 10403045515)) (node (lf 1126004372998078634) (lf 1022431477910601798) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 131407277777063) (lf 11006345252) (lf 131407277777063) (lf 131407277777063)) (lf 3449251)) (node (node (lf 3825410071) (lf 1135026961187029076) (lf 3825410071) (lf 3825410071)) (node (lf 7047094345) (lf 7969669057857863204878) (lf 7047094345) (lf 7047094345)) (node (lf 16175177957) (lf 120960238452816) (lf 16175177957) (lf 16175177957)) (lf 16912539772)) (node (node (lf 55528894341157) (lf 124803965255692) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211661586583) (lf 91269397528596) (lf 118211661586583) (lf 118211661586583)) (lf 8120901689) (lf 119858310889516))) (node (node (node (lf 1597603) (lf 1135009369000722486) (lf 1597603) (lf 1597603)) (node (lf 16174686381) (lf 1022431475628900388) (lf 16174686381) (lf 16174686381)) (node (lf 140202833862875) (lf 114359544709146) (lf 140202833862875) (lf 140202833862875)) (lf 3522875)) (node (node (lf 1187857) (lf 15435874388) (lf 1187857) (lf 1187857)) (node (lf 516155) (lf 15235481688) (lf 516155) (lf 516155)) (node (lf 108807751488355205487591464) (lf 8560118009296671146032) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 11543830572)) (node (node (lf 12550627475) (lf 1135039055815114836) (lf 12550627475) (lf 12550627475)) (node (lf 119860392116362) (lf 882783596853854222) (lf 119860392116362) (lf 119860392116362)) (lf 1974385) (lf 1026938371845161046)) (node (node (lf 88859811120682653817520134) (lf 1022408384407977998) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 66526426865737) (lf 7010456384819777716246) (lf 66526426865737) (lf 66526426865737)) (lf 1711436585126035516) (lf 8855446056262632734764))) (node (node (node (lf 1237127) (lf 1135026961187029046) (lf 1237127) (lf 1237127)) (node (lf 101716973740197) (lf 1044959919260631078) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332555800657) (lf 122052099407904) (lf 53332555800657) (lf 53332555800657)) (lf 3424599)) (node (node (lf 936845489248256140) (lf 136354072559706) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4765294659) (lf 675616912067182604) (lf 4765294659) (lf 4765294659)) (node (lf 9150634525732254580904) (lf 122058139484216) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 1116991672560844852)) (node (node (lf 14765162636) (lf 8486529214475047567450) (lf 14765162636) (lf 14765162636)) (node (lf 132506252353681) (lf 9529950222) (lf 132506252353681) (lf 132506252353681)) (lf 8892402629997261095088) (lf 1135032459483644004)) (node (node (lf 7046897705) (lf 1022431474555158548) (lf 7046897705) (lf 7046897705)) (node (lf 1117012018962432152) (lf 10066591766) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1148555359906676926) (lf 837768492375031860))) (node (node (node (lf 1384581) (lf 136351925076026) (lf 1384581) (lf 1384581)) (node (lf 11511308765289750265880) (lf 15235219512) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1859779) (lf 14764703776) (lf 1859779) (lf 1859779)) (lf 3457383)) (node (node (lf 10182981044251920580612) (lf 138554572243056) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 98531217821732469624815622) (lf 8191291194421656813580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958059) (lf 120959030493246) (lf 1958059) (lf 1958059)) (lf 1026922978682372154)) (node (node (lf 6375858203) (lf 9372081019704308629600) (lf 6375858203) (lf 6375858203)) (node (lf 51132995510293) (lf 8560289127390813863950) (lf 51132995510293) (lf 51132995510293)) (lf 991333) (lf 8412526040109193527340)) (node (node (lf 11611234443) (lf 1022439171270885398) (lf 11611234443) (lf 11611234443)) (node (lf 9224371956933029675162) (lf 8191210135125922136086) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227925) (lf 1008905279020630068)))) (node (node (node (node (lf 1138821) (lf 8855473082258443518004) (lf 1138821) (lf 1138821)) (node (lf 1062946280693858444) (lf 124808529051680) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1826911) (lf 10335027226) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 13624369291) (lf 8855464078357723643962) (lf 13624369291) (lf 13624369291)) (node (lf 9224227823600260169882) (lf 1044959921408114758) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266394310) (lf 122056797306916) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3416479)) (node (node (lf 5972893717) (lf 1135030259721961556) (lf 5972893717) (lf 5972893717)) (node (lf 14564270279) (lf 82472901722126) (lf 14564270279) (lf 14564270279)) (node (lf 15906676909) (lf 120960775323736) (lf 15906676909) (lf 15906676909)) (lf 117656804573268)) (node (node (lf 99517413499043) (lf 1022418279878557708) (lf 99517413499043) (lf 99517413499043)) (node (lf 9076798002144061571270) (lf 936830091722719252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905775325369) (lf 138550008840236))) (node (node (node (lf 303109) (lf 15033172022) (lf 303109) (lf 303109)) (node (lf 1080961228892078224) (lf 16845668388) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123160269373654) (lf 122056126218266) (lf 123160269373654) (lf 123160269373654)) (lf 3309885)) (node (node (lf 2214731789) (lf 17046683732) (lf 2214731789) (lf 2214731789)) (node (lf 8523341879) (lf 15235514460) (lf 8523341879) (lf 8523341879)) (node (lf 136905372803303) (lf 114361021104176) (lf 136905372803303) (lf 136905372803303)) (lf 1035922481221517356)) (node (node (lf 14698373275) (lf 1144052852273938516) (lf 14698373275) (lf 14698373275)) (node (lf 6241787917) (lf 999877188910317582) (lf 6241787917) (lf 6241787917)) (lf 111225344864161882050265136) (lf 1026940570868416602)) (node (node (lf 126455112851590) (lf 1044959917650018318) (lf 126455112851590) (lf 126455112851590)) (node (lf 103972048137830297584074776) (lf 8191048005539336503318) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2089087) (lf 9371972904725949218860))) (node (node (node (lf 335889) (lf 1135033558256894006) (lf 335889) (lf 335889)) (node (lf 101167217918116) (lf 1130512369932877872) (lf 101167217918116) (lf 101167217918116)) (node (lf 12986944728738600517712) (lf 999903577189629984) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277145)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (node (lf 13624729795) (lf 936825693675978764) (lf 13624729795) (lf 13624729795)) (node (lf 909387) (lf 13288128572) (lf 909387) (lf 909387)) (lf 1105974)) (node (node (lf 6375612443) (lf 9298194960918998990938) (lf 6375612443) (lf 6375612443)) (node (lf 131956429430928) (lf 104463134605326) (lf 131956429430928) (lf 131956429430928)) (lf 2056439) (lf 1080990363466727526)) (node (node (lf 15637749927) (lf 15234924564) (lf 15637749927) (lf 15637749927)) (node (lf 1558297154291458122) (lf 747680005542428694) (lf 1558297154291458122) (lf 1558297154291458122)) (lf 3547567) (lf 8412553066105004310580))) (node (node (node (lf 1646737) (lf 1026922976333430842) (lf 1646737) (lf 1646737)) (node (lf 16711622837) (lf 124808529051708) (lf 16711622837) (lf 16711622837)) (node (lf 130307766132933) (lf 747687702123823140) (lf 130307766132933) (lf 130307766132933)) (lf 3359083)) (node (node (lf 810731505810817156) (lf 139654889193596) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1035937878814244998) (lf 127552744914956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1663147) (lf 8191291225207982391364) (lf 1663147) (lf 1663147)) (lf 1135009369605242938)) (node (node (lf 6375858191) (lf 9372026978707803340900) (lf 6375858191) (lf 6375858191)) (node (lf 48934106488855) (lf 6789077440436839301140) (lf 48934106488855) (lf 48934106488855)) (lf 1024085) (lf 11543167020)) (node (node (lf 26941055131661) (lf 124804904779802) (lf 26941055131661) (lf 26941055131661)) (node (lf 1810525) (lf 8117504223624242528278) (lf 1810525) (lf 1810525)) (lf 3227927) (lf 1116991671688134708)))) (node (node (node (node (lf 1204359) (lf 9372026952319524274228) (lf 1204359) (lf 1204359)) (node (lf 4228177935) (lf 127558583386144) (lf 4228177935) (lf 4228177935)) (node (lf 69825498701911) (lf 101165404979226) (lf 69825498701911) (lf 69825498701911)) (lf 3211577)) (node (node (lf 11610988683) (lf 9298239979323086733370) (lf 11610988683) (lf 11610988683)) (node (lf 68723570810925) (lf 1022438075651555408) (lf 68723570810925) (lf 68723570810925)) (node (lf 1908841) (lf 8560118003799113007142) (lf 1908841) (lf 1908841)) (lf 3441023)) (node (node (lf 10268893333) (lf 1117018059967332436) (lf 10268893333) (lf 10268893333)) (node (lf 15638012101) (lf 7969687072256372719630) (lf 15638012101) (lf 15638012101)) (node (lf 8523751535) (lf 127558247841886) (lf 8523751535) (lf 8523751535)) (lf 125353386082388)) (node (node (lf 125906229502117) (lf 1022435872064864268) (lf 125906229502117) (lf 125906229502117)) (node (lf 9076798002144061472918) (lf 114359142055956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905708208312) (lf 1080958476085788716))) (node (node (node (lf 1351813) (lf 16912449590) (lf 1351813) (lf 1351813)) (node (lf 12550824099) (lf 1022421580158320678) (lf 12550824099) (lf 12550824099)) (node (lf 139652943790294) (lf 11140382752) (lf 139652943790294) (lf 139652943790294)) (lf 3162439)) (node (node (lf 5436088337) (lf 131955757547606) (lf 5436088337) (lf 5436088337)) (node (lf 17047216314) (lf 15571116136) (lf 17047216314) (lf 17047216314)) (node (lf 132506789388457) (lf 122057602613296) (lf 132506789388457) (lf 132506789388457)) (lf 12080685108)) (node (node (lf 10403094669) (lf 9150666042126304673878) (lf 10403094669) (lf 10403094669)) (node (lf 12249124504285802479628) (lf 7674593210272011567118) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 132507192074417) (lf 1035953267681312868)) (node (node (lf 3288670247) (lf 124804502126612) (lf 3288670247) (lf 3288670247)) (node (lf 123709622509721) (lf 82467398877206) (lf 123709622509721) (lf 123709622509721)) (lf 1720444884026638398) (lf 9372080991117006307372))) (node (node (node (lf 598057) (lf 1144050653250650166) (lf 598057) (lf 598057)) (node (lf 101167217803412) (lf 1044959919931719728) (lf 101167217803412) (lf 101167217803412)) (node (lf 123710025179345) (lf 13153894432) (lf 123710025179345) (lf 123710025179345)) (lf 3473755)) (node (node (lf 10403111059) (lf 131956697071716) (lf 10403111059) (lf 10403111059)) (node (lf 1613893) (lf 90169349013516) (lf 1613893) (lf 1613893)) (node (lf 1958125) (lf 999920069864292412) (lf 1958125) (lf 1958125)) (lf 131950321729590)) (node (node (lf 4228128783) (lf 9372081016405773746266) (lf 4228128783) (lf 4228128783)) (node (lf 14430134467) (lf 7969930266636251168782) (lf 14430134467) (lf 14430134467)) (lf 2056419) (lf 1144040758250029158)) (node (node (lf 12416589993) (lf 1022407285433204758) (lf 12416589993) (lf 12416589993)) (node (lf 1558297154224209946) (lf 101165136543766) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227913) (lf 12080283700))) (node (node (node (lf 7379454317793767374980) (lf 1144016568389894202) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1531963) (lf 2056252) (lf 1531963) (lf 1531963)) (node (lf 1062977070778040484) (lf 8560081973902582349860) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3539307)) (node (node (lf 83573018345606) (lf 1080981565829988436) (lf 83573018345606) (lf 83573018345606)) (node (lf 4899528773) (lf 81373390077966) (lf 4899528773) (lf 4899528773)) (node (lf 8389533805) (lf 118760409858116) (lf 8389533805) (lf 8389533805)) (lf 15033491552)) (node (node (lf 1335331) (lf 9298240003512342544486) (lf 1335331) (lf 1335331)) (node (lf 122610110882003) (lf 84672327663636) (lf 122610110882003) (lf 122610110882003)) (lf 696373) (lf 102266124582956)) (node (node (lf 33538393350157) (lf 1022435873004388378) (lf 33538393350157) (lf 33538393350157)) (node (lf 6241869909) (lf 118757322850326) (lf 6241869909) (lf 6241869909)) (lf 3195173) (lf 8855401024664405458996)))) (node (node (node (node (lf 1335435) (lf 963872580610506806) (lf 1335435) (lf 1335435)) (node (lf 7583703085) (lf 1022413883442593828) (lf 7583703085) (lf 7583703085)) (node (lf 6376087639) (lf 7969849208440028119066) (lf 6376087639) (lf 6376087639)) (lf 3391803)) (node (node (lf 79174434898054) (lf 9372080998813587701818) (lf 79174434898054) (lf 79174434898054)) (node (lf 1564735) (lf 16846028880) (lf 1564735) (lf 1564735)) (node (lf 66528037642341) (lf 8117504232420335550502) (lf 66528037642341) (lf 66528037642341)) (lf 810742499852582956)) (node (node (lf 14563877013) (lf 1117019159478976596) (lf 14563877013) (lf 14563877013)) (node (lf 8560262142083443769540) (lf 747675606019473422) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16175194343) (lf 138547391594580)) (node (node (lf 8412526040113556504708) (lf 1022399588314824718) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 66526426882133) (lf 122055723565076) (lf 66526426882133) (lf 66526426882133)) (lf 2089211) (lf 8265105209906579554348))) (node (node (node (lf 188423) (lf 138546787287094) (lf 188423) (lf 188423)) (node (lf 33538930286629) (lf 1022431475763118118) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332690051105) (lf 104457765879840) (lf 53332690051105) (lf 53332690051105)) (lf 3457357)) (node (node (lf 14026940559) (lf 123159932829786) (lf 14026940559) (lf 14026940559)) (node (lf 1556664) (lf 78074720927756) (lf 1556664) (lf 1556664)) (node (lf 136905372803241) (lf 8117504242315940200504) (lf 136905372803241) (lf 136905372803241)) (lf 1026919680013271092)) (node (node (lf 10335977612) (lf 8412724223781565628506) (lf 10335977612) (lf 10335977612)) (node (lf 7584096337) (lf 8191183109130111352846) (lf 7584096337) (lf 7584096337)) (lf 132507057660081) (lf 1117018060839911524)) (node (node (lf 3825541157) (lf 1022418280415428628) (lf 3825541157) (lf 3825541157)) (node (lf 136904298930329) (lf 972859988789952534) (lf 136904298930329) (lf 136904298930329)) (lf 140203773386943) (lf 1026919677798301748))) (node (node (node (lf 1384583) (lf 123157785346106) (lf 1384583) (lf 1384583)) (node (lf 1396149973036613654) (lf 1022424879901212728) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 123709958062288) (lf 13959299104) (lf 123709958062288) (lf 123709958062288)) (lf 3375457)) (node (node (lf 14161240211) (lf 131956831289446) (lf 14161240211) (lf 14161240211)) (node (lf 1026930679425286276) (lf 9395732492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941675) (lf 7969876249829001691198) (lf 1941675) (lf 1941675)) (lf 139647037456438)) (node (node (lf 4228079639) (lf 8855473106447699329120) (lf 4228079639) (lf 4228079639)) (node (lf 981902380672499858) (lf 8191327224318187470862) (lf 981902380672499858) (lf 981902380672499858)) (lf 1859763) (lf 98967589650476)) (node (node (lf 3959791659) (lf 1022425977131155478) (lf 3959791659) (lf 3959791659)) (node (lf 121510733439131) (lf 999881586957058070) (lf 121510733439131) (lf 121510733439131)) (lf 3244301) (lf 136351522422836))) (node (node (node (lf 9597722763) (lf 9150548933142830039098) (lf 9597722763) (lf 9597722763)) (node (lf 1414163272302936090) (lf 1022431477776384068) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1892455) (lf 8560118002699601379364) (lf 1892455) (lf 1892455)) (lf 3457393)) (node (node (lf 117657878806662) (lf 1026940568519524436) (lf 117657878806662) (lf 117657878806662)) (node (lf 5436416069) (lf 7010438366023221690382) (lf 5436416069) (lf 5436416069)) (node (lf 7315693613) (lf 8191345269503022563398) (lf 7315693613) (lf 7315693613)) (lf 16107233392)) (node (node (lf 12013838499) (lf 9372081023002843512934) (lf 12013838499) (lf 12013838499)) (node (lf 122610110881943) (lf 9932374036) (lf 122610110881943) (lf 122610110881943)) (lf 17114783975) (lf 8264979109117012951084)) (node (node (lf 97318390243469) (lf 16845586458) (lf 97318390243469) (lf 97318390243469)) (node (lf 68725987057749) (lf 122055857782806) (lf 68725987057749) (lf 68725987057749)) (lf 3309863) (lf 8412724202890844700724))))) (node (node (node (node (node (lf 155659) (lf 9150611980239078457396) (lf 155659) (lf 155659)) (node (lf 8707655931444491223180) (lf 15234203680) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16980353243) (lf 972862187813208090) (lf 16980353243) (lf 16980353243)) (lf 3211569)) (node (node (lf 11476787339) (lf 8412724206189379584058) (lf 11476787339) (lf 11476787339)) (node (lf 1126004372998078618) (lf 1022435875957178438) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 128108608413863) (lf 7969849213937586257956) (lf 128108608413863) (lf 128108608413863)) (lf 3187075)) (node (node (lf 5972893719) (lf 1144034160575987796) (lf 5972893719) (lf 5972893719)) (node (lf 7047159881) (lf 8117243010447808053262) (lf 7047159881) (lf 7047159881)) (node (lf 16980517101) (lf 122059750096976) (lf 16980517101) (lf 16980517101)) (lf 17046741118)) (node (node (lf 88253503491431971867082756) (lf 1022407284762116108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 122609976533143) (lf 96766955749396) (lf 122609976533143) (lf 122609976533143)) (lf 66527500640313) (lf 123156845821996))) (node (node (node (lf 7158066364012550996100) (lf 1144016568389681206) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132503030833297) (lf 1022438072698765348) (lf 132503030833297) (lf 132503030833297)) (node (lf 140202833862871) (lf 118757591285786) (lf 140202833862871) (lf 140202833862871)) (lf 3195197)) (node (node (lf 1140973581) (lf 16107044948) (lf 1140973581) (lf 1140973581)) (node (lf 8523341883) (lf 16846094424) (lf 8523341883) (lf 8523341883)) (node (lf 108807751488355205353373736) (lf 11811651632) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 94566926155820)) (node (node (lf 14698111123) (lf 1144046255204073556) (lf 14698111123) (lf 14698111123)) (node (lf 6241787979) (lf 936826793187606542) (lf 6241787979) (lf 6241787979)) (lf 62129454063665) (lf 1035945571099918422)) (node (node (lf 92370185240710) (lf 1130512367651176462) (lf 92370185240710) (lf 92370185240710)) (node (lf 66526963769417) (lf 7231817313704694988822) (lf 66526963769417) (lf 66526963769417)) (lf 139105000063196) (lf 9298167914032467279916))) (node (node (node (lf 1368199) (lf 1135030259721961526) (lf 1368199) (lf 1368199)) (node (lf 101716973740181) (lf 15235072038) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332555800609) (lf 491552) (lf 53332555800609) (lf 53332555800609)) (lf 3539287)) (node (node (lf 1204243) (lf 138553095848026) (lf 1204243) (lf 1204243)) (node (lf 13356277955) (lf 82472767504396) (lf 13356277955) (lf 13356277955)) (node (lf 9150666052579047833768) (lf 999903577189630012) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 1135006070465789959)) (node (node (lf 2214813719) (lf 8855464095949909688410) (lf 2214813719) (lf 2214813719)) (node (lf 131956429430984) (lf 7969849201842958352398) (lf 131956429430984) (lf 131956429430984)) (lf 1085498367919390896) (lf 1144039658604183652)) (node (node (lf 11342766245) (lf 1022435872601735188) (lf 11342766245) (lf 11342766245)) (node (lf 9150593986187843141784) (lf 6125057705276382412822) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 9408965512754617893054) (lf 7896044232040197341236))) (node (node (node (lf 1646725) (lf 138550948364346) (lf 1646725) (lf 1646725)) (node (lf 11511308765289616048152) (lf 16845832248) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1859747) (lf 1044957166320730144) (lf 1859747) (lf 1859747)) (lf 3539303)) (node (node (lf 10182981059645284720644) (lf 139654083887216) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 127008023060679) (lf 114358605185036) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859787) (lf 122058542137406) (lf 1859787) (lf 1859787)) (lf 1035930177937129530)) (node (node (lf 4228046863) (lf 9298194966416557129828) (lf 4228046863) (lf 4228046863)) (node (lf 1761367) (lf 122055320911886) (lf 1761367) (lf 1761367)) (lf 991317) (lf 8855247897879028072492)) (node (node (lf 12550758563) (lf 1044959918186889238) (lf 12550758563) (lf 12550758563)) (node (lf 9224371956933029609626) (lf 104463671476246) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277077) (lf 1026919677798547508)))) (node (node (node (node (lf 1204357) (lf 9150620987438333214772) (lf 1204357) (lf 1204357)) (node (lf 4228259879) (lf 124809065988128) (lf 4228259879) (lf 4228259879)) (node (lf 53332690034775) (lf 90170288537626) (lf 53332690034775) (lf 53332690034775)) (lf 3473719)) (node (node (lf 7453250302387237781643) (lf 9150611983537613340730) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33539064504365) (lf 15235334214) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076870068535266394278) (lf 6789194543922755797030) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359103)) (node (node (lf 3825475609) (lf 1144037459110920276) (lf 3825475609) (lf 3825475609)) (node (lf 15638012103) (lf 693632410088325134) (lf 15638012103) (lf 15638012103)) (node (lf 16980484269) (lf 122060286967896) (lf 16980484269) (lf 16980484269)) (lf 119855827861588)) (node (node (lf 125905692565667) (lf 124803965485068) (lf 125905692565667) (lf 125905692565667)) (node (lf 8191327264458147414166) (lf 9932603412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136904835801273) (lf 963864884029325356))) (node (node (node (lf 565253) (lf 15301640246) (lf 565253) (lf 565253)) (node (lf 12550840499) (lf 1022413883576811558) (lf 12550840499) (lf 12550840499)) (node (lf 1144037465621479638) (lf 127553684439066) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3547567)) (node (node (lf 3288473613) (lf 119861129461846) (lf 3288473613) (lf 3288473613)) (node (lf 8523341879) (lf 16846127196) (lf 8523341879) (lf 8523341879)) (node (lf 132506789404873) (lf 118759067680816) (lf 132506789404873) (lf 132506789404873)) (lf 1035922481355735084)) (node (node (lf 120409073868947) (lf 8855419057754612645974) (lf 120409073868947) (lf 120409073868947)) (node (lf 6241689613) (lf 1044913185855111182) (lf 6241689613) (lf 6241689613)) (lf 13577312605488510795824) (lf 1026943869403299936)) (node (node (lf 126455045701766) (lf 15234875406) (lf 126455045701766) (lf 126455045701766)) (node (lf 103972048137830297449857048) (lf 84672461881366) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 210015244632158) (lf 9371981911925203976236))) (node (node (node (lf 598033) (lf 1144040757645852726) (lf 598033) (lf 598033)) (node (lf 101167217918100) (lf 1022431476434206768) (lf 101167217918100) (lf 101167217918100)) (node (lf 12986944728738600452128) (lf 12751192096) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3359067)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (node (lf 14161600707) (lf 999876089398689804) (lf 14161600707) (lf 14161600707)) (node (lf 909355) (lf 13959299132) (lf 909355) (lf 909355)) (lf 8926167094)) (node (node (lf 2214780943) (lf 9298239996915272777818) (lf 2214780943) (lf 2214780943)) (node (lf 1080987069898621072) (lf 107761669537806) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2023651) (lf 1117019160485757030)) (node (node (lf 11879653541) (lf 16845537300) (lf 11879653541) (lf 11879653541)) (node (lf 1558297154291458074) (lf 91269531746326) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3383707) (lf 8855274923874838855732))) (node (node (node (lf 1384601) (lf 1080966172667183162) (lf 1384601) (lf 1384601)) (node (lf 16711622825) (lf 124809065988156) (lf 16711622825) (lf 16711622825)) (node (lf 130307766132901) (lf 8560036937906308562980) (lf 130307766132901) (lf 130307766132901)) (lf 3391851)) (node (node (lf 1237015) (lf 981902372551442516) (lf 1237015) (lf 1237015)) (node (lf 8486466154191170060422) (lf 666610812324053006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023323630321834) (lf 8560226106682844512324) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 1106004)) (node (node (lf 6509830169) (lf 9298276031209849946212) (lf 6509830169) (lf 6509830169)) (node (lf 52232641372183) (lf 7231799298206673846292) (lf 52232641372183) (lf 52232641372183)) (lf 1024053) (lf 94563637575724)) (node (node (lf 33538124898341) (lf 1022408385213284378) (lf 33538124898341) (lf 33538124898341)) (node (lf 53332555817045) (lf 8191291199919214952470) (lf 53332555817045) (lf 53332555817045)) (lf 3211553) (lf 1135006070466052148)))) (node (node (node (node (lf 1335431) (lf 9372080995515052818484) (lf 1335431) (lf 1335431)) (node (lf 11142328850567661961254) (lf 1859616) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 6510338135) (lf 855768595756974106) (lf 6510338135) (lf 6510338135)) (lf 3227961)) (node (node (lf 11611021453) (lf 9372026955618059157562) (lf 11611021453) (lf 11611021453)) (node (lf 1423171021246464044) (lf 1022439175163199568) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 62129454243941) (lf 972868784883204134) (lf 62129454243941) (lf 62129454243941)) (lf 3473791)) (node (node (lf 12416393367) (lf 1135032458745249876) (lf 12416393367) (lf 12416393367)) (node (lf 14564335817) (lf 8117261024846317568014) (lf 14564335817) (lf 14564335817)) (lf 925807) (lf 126452897726548)) (node (node (lf 6641602578041397330052) (lf 1022438071088152588) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9076798001593970114710) (lf 118757188632596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1121531562716496056) (lf 1116987273641623596))) (node (node (node (lf 1613957) (lf 117653516222518) (lf 1613957) (lf 1613957)) (node (lf 12550824083) (lf 1022424878693253158) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 11811553312) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 5436219409) (lf 136353804124246) (lf 5436219409) (lf 5436219409)) (node (lf 12819308721) (lf 16846225512) (lf 12819308721) (lf 12819308721)) (node (lf 136904835899593) (lf 936849882932019256) (lf 136904835899593) (lf 136904835899593)) (lf 12080701492)) (node (node (lf 14832328853) (lf 9372026971011221946454) (lf 14832328853) (lf 14832328853)) (node (lf 12249124504285802430476) (lf 91268994875406) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 132507191877809) (lf 1080989263820882020)) (node (node (lf 3825541159) (lf 1022407285298987028) (lf 3825541159) (lf 3825541159)) (node (lf 136903762043081) (lf 855766396733489174) (lf 136903762043081) (lf 136903762043081)) (lf 1720444884026638398) (lf 12080037940))) (node (node (node (lf 79791760605869320014184452) (lf 1144052852273938486) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 31339772698647) (lf 15235153968) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709890961617) (lf 936857579513495584) (lf 123709890961617) (lf 123709890961617)) (lf 3490139)) (node (node (lf 12013723795) (lf 136354743648356) (lf 12013723795) (lf 12013723795)) (node (lf 6778691653) (lf 91268860657676) (lf 6778691653) (lf 6778691653)) (node (lf 1941731) (lf 14764703804) (lf 1941731) (lf 1941731)) (lf 136348368306230)) (node (node (lf 6375612431) (lf 8486529217773582450784) (lf 6375612431) (lf 6375612431)) (node (lf 14430134419) (lf 8117504219226196017166) (lf 14430134419) (lf 14430134419)) (lf 2056403) (lf 1135043454465704056)) (node (node (lf 15637815465) (lf 1022408384944848918) (lf 15637815465) (lf 15637815465)) (node (lf 122610379350227) (lf 855766396733718550) (lf 122610379350227) (lf 122610379350227)) (lf 3260681) (lf 119858847760436))) (node (node (node (lf 1138699) (lf 8265105217603160948794) (lf 1138699) (lf 1138699)) (node (lf 1414164371881812010) (lf 1022431477373730878) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 8707908163813707907236) (lf 96768029491236) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3285391)) (node (node (lf 963853893275631750) (lf 1135024762163740756) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5436416071) (lf 675618011578810382) (lf 5436416071) (lf 5436416071)) (node (lf 925805) (lf 8191345268403510935620) (lf 925805) (lf 925805)) (lf 15301927012)) (node (node (lf 2617548835) (lf 9372026979807314968678) (lf 2617548835) (lf 2617548835)) (node (lf 119311441748167) (lf 828743699054985236) (lf 119311441748167) (lf 119311441748167)) (lf 17114800375) (lf 837764094328520748)) (node (node (lf 33538124849165) (lf 1022438072027676698) (lf 33538124849165) (lf 33538124849165)) (node (lf 68725718605909) (lf 8191345243114743496726) (lf 68725718605909) (lf 68725718605909)) (lf 3227941) (lf 9150566944242804670516)))) (node (node (node (node (lf 1597579) (lf 1008908577555300406) (lf 1597579) (lf 1597579)) (node (lf 11216124826914660876304) (lf 1022418281489170468) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8523604059) (lf 8191210137324945391642) (lf 8523604059) (lf 8523604059)) (lf 3440955)) (node (node (lf 79174434898054) (lf 14362001492) (lf 79174434898054) (lf 79174434898054)) (node (lf 4228341815) (lf 1022438076188426328) (lf 4228341815) (lf 4228341815)) (node (lf 62129454227497) (lf 114360350015526) (lf 62129454227497) (lf 62129454227497)) (lf 94566925910060)) (node (node (lf 14564139161) (lf 1135033558256894036) (lf 14564139161) (lf 14564139161)) (node (lf 745547) (lf 828740400520101902) (lf 745547) (lf 745547)) (lf 17114734831) (lf 138547525812308)) (node (node (lf 8412526040113757855876) (lf 1130485979371716622) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 66526963769431) (lf 127553281785876) (lf 66526963769431) (lf 66526963769431)) (lf 2056411) (lf 9150548925446248644652))) (node (node (node (lf 319495) (lf 139646433132598) (lf 319495) (lf 319495)) (node (lf 33538930286613) (lf 1022435873809694758) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332690018385) (lf 107756703416352) (lf 53332690018385) (lf 53332690018385)) (lf 3490125)) (node (node (lf 11879456909) (lf 125358956118106) (lf 11879456909) (lf 11879456909)) (node (lf 1556656) (lf 6493920523659648335884) (lf 1556656) (lf 1556656)) (node (lf 9150666052579048063176) (lf 114361557975096) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 1026919680147488820)) (node (node (lf 120956615032972) (lf 8855446081551400173658) (lf 120956615032972) (lf 120956615032972)) (node (lf 7583965201) (lf 101164599672846) (lf 7583965201) (lf 7583965201)) (lf 132506789224625) (lf 1117018059967332359)) (node (node (lf 7046766629) (lf 124804502355988) (lf 7046766629) (lf 7046766629)) (node (lf 1117015867454570696) (lf 990874387567869974) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1148555360443678942) (lf 1080962874132054068))) (node (node (node (lf 1646727) (lf 125356808634426) (lf 1646727) (lf 1646727)) (node (lf 1515577) (lf 1022431476971077688) (lf 1515577) (lf 1515577)) (node (lf 123709823844560) (lf 999917870841004064) (lf 123709823844560) (lf 123709823844560)) (lf 3490145)) (node (node (lf 7748434236364146507923) (lf 136354877866086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125357547602052) (lf 7969849200743446724620) (lf 125357547602052) (lf 125357547602052)) (node (lf 1958115) (lf 114361960628286) (lf 1958115) (lf 1958115)) (lf 12483354682)) (node (node (lf 6375563287) (lf 9298194964217533874272) (lf 6375563287) (lf 6375563287)) (node (lf 51133264076869) (lf 118756785979406) (lf 51133264076869) (lf 51133264076869)) (lf 1728691) (lf 810742496564248620)) (node (node (lf 483371) (lf 1022431474689376278) (lf 483371) (lf 483371)) (node (lf 122610245066907) (lf 10066821142) (lf 122610245066907) (lf 122610245066907)) (lf 3260685) (lf 138550545711156))) (node (node (node (lf 10403029131) (lf 9298122885732774887482) (lf 10403029131) (lf 10403029131)) (node (lf 1414164371814563866) (lf 1044959921273897028) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 57731273252903) (lf 101166076067876) (lf 57731273252903) (lf 57731273252903)) (lf 3482023)) (node (node (lf 1253401) (lf 1035947767908483156) (lf 1253401) (lf 1253401)) (node (lf 5973286981) (lf 7231799294908138962958) (lf 5973286981) (lf 5973286981)) (node (lf 1024109) (lf 8560262142076933308496) (lf 1024109) (lf 1024109)) (lf 16643981319)) (node (node (lf 12013854883) (lf 9298276037806919712880) (lf 12013854883) (lf 12013854883)) (node (lf 119311441649815) (lf 7231862348601457147924) (lf 119311441649815) (lf 119311441649815)) (lf 17114783959) (lf 8412553061706957799468)) (node (node (lf 130304007577765) (lf 124805575901216) (lf 130304007577765) (lf 130304007577765)) (node (lf 8389402717) (lf 127553416003606) (lf 8389402717) (lf 8389402717)) (lf 3408175) (lf 9298167918430513791028))))) (node (node (node (node (node (lf 286731) (lf 9298185932829023305780) (lf 286731) (lf 286731)) (node (lf 1062946280693907596) (lf 124807723647008) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16980386013) (lf 990876586591125530) (lf 16980386013) (lf 16980386013)) (lf 3309873)) (node (node (lf 13624270987) (lf 9298167921729048674362) (lf 13624270987) (lf 13624270987)) (node (lf 1126004372998013082) (lf 1022438074980466758) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 131407143297191) (lf 107763145932836) (lf 131407143297191) (lf 131407143297191)) (lf 3219847)) (node (node (lf 2214797333) (lf 1026943867054456916) (lf 2214797333) (lf 2214797333)) (node (lf 13490512069) (lf 8191029986742780477454) (lf 13490512069) (lf 13490512069)) (node (lf 16175177901) (lf 127557308317776) (lf 16175177901) (lf 16175177901)) (lf 17046757502)) (node (node (lf 88255274414891845003001860) (lf 1022408384273760268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 135804653068439) (lf 7674674278363839266836) (lf 135804653068439) (lf 135804653068439)) (lf 136905775456473) (lf 125355869110316))) (node (node (node (lf 106501) (lf 688182) (lf 106501) (lf 106501)) (node (lf 16174686377) (lf 1044959919126413348) (lf 16174686377) (lf 16174686377)) (node (lf 140202699612375) (lf 8191345245313766752282) (lf 140202699612375) (lf 140202699612375)) (lf 3244349)) (node (node (lf 2214731791) (lf 16643981396) (lf 2214731791) (lf 2214731791)) (node (lf 8523341883) (lf 1022439175968505948) (lf 8523341883) (lf 8523341883)) (node (lf 132506789404901) (lf 104465416306736) (lf 132506789404901) (lf 132506789404901)) (lf 1026915281966759980)) (node (node (lf 12550627467) (lf 1135043453861691476) (lf 12550627467) (lf 12550627467)) (node (lf 6241787973) (lf 972855590743441422) (lf 6241787973) (lf 6241787973)) (lf 13577312605488510992464) (lf 1080981567373705302)) (node (node (lf 1035920284480454790) (lf 1022431474152505358) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 103971162662587912732344344) (lf 7969687076654419230742) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16980590828) (lf 9371954890327439704108))) (node (node (node (lf 1630343) (lf 1144037459110920246) (lf 1630343) (lf 1630343)) (node (lf 99517816152213) (lf 16845684774) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332555735073) (lf 972881979022753824) (lf 53332555735073) (lf 53332555735073)) (lf 3211609)) (node (node (lf 1543675923) (lf 139652607492186) (lf 1543675923) (lf 1543675923)) (node (lf 13624713411) (lf 84671790792716) (lf 13624713411) (lf 13624713411)) (node (lf 9150666052578913616040) (lf 999906875724562492) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 1144013270459334708)) (node (node (lf 2214813711) (lf 9298185953719744233562) (lf 2214813711) (lf 2214813711)) (node (lf 123159329702032) (lf 8117423154432903200782) (lf 123159329702032) (lf 123159329702032)) (lf 1085498367650955440) (lf 1144039658738401380)) (node (node (lf 11879653543) (lf 1022438071625023508) (lf 11879653543) (lf 11879653543)) (node (lf 1117015867454455960) (lf 738672806287671318) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3416479) (lf 8043618184630142189620))) (node (node (node (lf 1253521) (lf 963872580610719802) (lf 1253521) (lf 1253521)) (node (lf 12416622761) (lf 124807320944700) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 14898937888) (lf 1876069) (lf 1876069)) (lf 3228009)) (node (node (lf 12147925139) (lf 138555109113976) (lf 12147925139) (lf 12147925139)) (node (lf 127008023044291) (lf 8191345237617185357836) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 8560181070686570725444) (lf 1859755) (lf 1859755)) (lf 1080966174076698682)) (node (node (lf 6375530511) (lf 9371981942711529554020) (lf 6375530511) (lf 6375530511)) (node (lf 52232775721031) (lf 127552879132686) (lf 52232775721031) (lf 52232775721031)) (lf 991285) (lf 9297969755648862617644)) (node (node (lf 12550758539) (lf 15234940950) (lf 12550758539) (lf 12550758539)) (node (lf 9224362949183415074970) (lf 107762206408726) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293461) (lf 1035926877187506228)))) (node (node (node (node (lf 1335429) (lf 9371981916323250487348) (lf 1335429) (lf 1335429)) (node (lf 3288653839) (lf 124809334456352) (lf 3288653839) (lf 3288653839)) (node (lf 69825498701915) (lf 91269800181786) (lf 69825498701915) (lf 69825498701915)) (lf 3522871)) (node (node (lf 1155085) (lf 9298185936127558189114) (lf 1155085) (lf 1155085)) (node (lf 68723570860085) (lf 16845946950) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076843046387410583718) (lf 8560081975002093977638) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3383707)) (node (node (lf 5972959257) (lf 1035953265466703956) (lf 5972959257) (lf 5972959257)) (node (lf 14027399365) (lf 7010456380421731205134) (lf 14027399365) (lf 14027399365)) (node (lf 1135039063399366828) (lf 122060555403356) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 123154362794068)) (node (node (lf 125906229436579) (lf 1022421578413490188) (lf 125906229436579) (lf 125906229436579)) (node (lf 9076798002144061571222) (lf 107762072190996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905708339416) (lf 981879282807242796))) (node (node (node (lf 1155205) (lf 16107044918) (lf 1155205) (lf 1155205)) (node (lf 12148170915) (lf 1022418281623388198) (lf 12148170915) (lf 12148170915)) (node (lf 139653010940122) (lf 11006148640) (lf 139653010940122) (lf 139653010940122)) (lf 3195205)) (node (node (lf 5435957261) (lf 123159664394326) (lf 5435957261) (lf 5435957261)) (node (lf 1040447) (lf 15235530846) (lf 1040447) (lf 1040447)) (node (lf 136905372803301) (lf 8191345257408394657840) (lf 136905372803301) (lf 136905372803301)) (lf 1080958477495304236)) (node (node (lf 120409073868939) (lf 9298140915524447191126) (lf 120409073868939) (lf 120409073868939)) (node (lf 12249124504285802479684) (lf 9529720846) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 13577312604388730732592) (lf 1035951068658057312)) (node (node (lf 1384489) (lf 16845488142) (lf 1384489) (lf 1384489)) (node (lf 123709622509769) (lf 747680004065984534) (lf 123709622509769) (lf 123709622509769)) (lf 210015244632126) (lf 9372026947921477763116))) (node (node (node (lf 335897) (lf 1144046255204073526) (lf 335897) (lf 335897)) (node (lf 828761849185206420) (lf 1022435874480783408) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123710025212121) (lf 891820483057057824) (lf 123710025212121) (lf 123710025212121)) (lf 3391835)) (node (node (lf 12013707411) (lf 139653010145376) (lf 12013707411) (lf 12013707411)) (node (lf 14161633475) (lf 9395503116) (lf 14161633475) (lf 14161633475)) (node (lf 614443) (lf 999917870841004092) (lf 614443) (lf 614443)) (lf 125353251864630)) (node (node (lf 4228128791) (lf 9372026973210245202010) (lf 4228128791) (lf 4228128791)) (node (lf 1080987069898621072) (lf 8560181040999756775438) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2023635) (lf 1135033558995271782)) (node (node (lf 12416524453) (lf 1022401787874983958) (lf 12416524453) (lf 12416524453)) (node (lf 12765570287955624935450) (lf 96767089967126) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3178761) (lf 9297996781644673400884))) (node (node (node (lf 1646745) (lf 1116994970223018042) (lf 1646745) (lf 1646745)) (node (lf 16711622809) (lf 127558583386172) (lf 16711622809) (lf 16711622809)) (node (lf 128108474179749) (lf 91270471270436) (lf 128108474179749) (lf 128108474179749)) (lf 3457387)) (node (node (lf 5838921751) (lf 1008923970718318676) (lf 5838921751) (lf 5838921751)) (node (lf 1035945575462789254) (lf 7231790287708884205582) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941613) (lf 114362363281476) (lf 1941613) (lf 1941613)) (lf 14362402902)) (node (node (lf 6509830161) (lf 9372063007504822370404) (lf 6509830161) (lf 6509830161)) (node (lf 1540282755513507862) (lf 7674521155976508391444) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 827477) (lf 1008900880973873196)) (node (node (lf 33538393350181) (lf 1022413882771505178) (lf 33538393350181) (lf 33538393350181)) (node (lf 6510321755) (lf 8560226081394077073430) (lf 6510321755) (lf 6510321755)) (lf 3244321) (lf 1144013269855010868)))) (node (node (node (node (lf 1597575) (lf 12482723894) (lf 1597575) (lf 1597575)) (node (lf 11142328850567661961230) (lf 2056224) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 8523620447) (lf 999883785980313626) (lf 8523620447) (lf 8523620447)) (lf 3277113)) (node (node (lf 774698310208405636) (lf 9298276008120105762874) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1423205656064114740) (lf 1044959922079203408) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 66527500755045) (lf 11140562982) (lf 66527500755045) (lf 66527500755045)) (lf 3506559)) (node (node (lf 14563877015) (lf 1144039658134208596) (lf 14563877015) (lf 14563877015)) (node (lf 15638077641) (lf 8191048001141289992206) (lf 15638077641) (lf 15638077641)) (lf 909415) (lf 136348368306260)) (node (node (lf 8412490009117514285188) (lf 15234859020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1777753) (lf 8191345242015231868948) (lf 1777753) (lf 1777753)) (lf 136904768684216) (lf 1135001672419541036))) (node (node (node (lf 1105927) (lf 119852807913526) (lf 1105927) (lf 1105927)) (node (lf 837768498751226002) (lf 1022425978204897318) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332690051161) (lf 999900278654697504) (lf 53332690051161) (lf 53332690051161)) (lf 3260743)) (node (node (lf 9731956877) (lf 138552827412566) (lf 9731956877) (lf 9731956877)) (node (lf 12752191664) (lf 639588115048153100) (lf 12752191664) (lf 12752191664)) (node (lf 136904835899561) (lf 972878680487854136) (lf 136904835899561) (lf 136904835899561)) (lf 98964972666932)) (node (node (lf 14832328845) (lf 9298276023513268551766) (lf 14832328845) (lf 14832328845)) (node (lf 1712209) (lf 96766553096206) (lf 1712209) (lf 1712209)) (lf 132507057856721) (lf 1080989262411497479)) (node (node (lf 7046766631) (lf 1022408384810631188) (lf 7046766631) (lf 7046766631)) (node (lf 136903762043033) (lf 882787994900365334) (lf 136903762043033) (lf 136903762043033)) (lf 140204310388927) (lf 98961684086836))) (node (node (node (lf 1187975) (lf 12482936890) (lf 1187975) (lf 1187975)) (node (lf 1396149973103861798) (lf 16845766704) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 123709958095064) (lf 13288128544) (lf 123709958095064) (lf 123709958095064)) (lf 3539291)) (node (node (lf 14161207443) (lf 138553766936676) (lf 14161207443) (lf 14161207443)) (node (lf 97926681115941660810297348) (lf 96766418878476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056429) (lf 14898937916) (lf 2056429) (lf 2056429)) (lf 138547391594550)) (node (node (lf 6375858209) (lf 8855464099248444571744) (lf 6375858209) (lf 6375858209)) (node (lf 14698569923) (lf 8191291195521168441358) (lf 14698569923) (lf 14698569923)) (lf 2056371) (lf 1144050653854679160)) (node (node (lf 15637881001) (lf 1130494776001740822) (lf 15637881001) (lf 15637881001)) (node (lf 122610379350219) (lf 972859988790181910) (lf 122610379350219) (lf 122610379350219)) (lf 3293449) (lf 123157382692916))) (node (node (node (lf 1006739467) (lf 8412679170193105797178) (lf 1006739467) (lf 1006739467)) (node (lf 1414164371881811994) (lf 1022435875420307518) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 1044961022799544484) (lf 828752495416639524) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3375473)) (node (node (lf 963853893275631750) (lf 1144031961552699476) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5973286983) (lf 6789077437138304417806) (lf 5973286983) (lf 5973286983)) (node (lf 8389501029) (lf 120959433146436) (lf 8389501029) (lf 8389501029)) (lf 15436144742)) (node (node (lf 11208532131) (lf 9298276032309361573990) (lf 11208532131) (lf 11208532131)) (node (lf 122610110881991) (lf 936830091722489876) (lf 122610110881991) (lf 122610110881991)) (lf 16712130791) (lf 7896044227642150830124)) (node (node (lf 97318390292645) (lf 1044959918455324698) (lf 97318390292645) (lf 97318390292645)) (node (lf 8389369947) (lf 120956346138646) (lf 8389369947) (lf 8389369947)) (lf 3260709) (lf 9298140896832749518900)))) (node (node (node (node (lf 1335443) (lf 1026922976333217846) (lf 1335443) (lf 1335443)) (node (lf 11879686313) (lf 124805576097828) (lf 11879686313) (lf 11879686313)) (node (lf 8523604055) (lf 104463939911706) (lf 8523604055) (lf 8523604055)) (lf 3473723)) (node (node (lf 9664848006) (lf 14630469716) (lf 9664848006) (lf 9664848006)) (node (lf 4228341815) (lf 1022439175700070488) (lf 4228341815) (lf 4228341815)) (node (lf 66527500738633) (lf 122056931524646) (lf 66527500738633) (lf 66527500738633)) (lf 837764097616855084)) (node (node (lf 1269787) (lf 1144040757645852756) (lf 1269787) (lf 1269787)) (node (lf 14698504387) (lf 78069352366094) (lf 14698504387) (lf 14698504387)) (lf 17114718439) (lf 139647037456468)) (node (node (lf 1368103) (lf 1022401787338113038) (lf 1368103) (lf 1368103)) (node (lf 53332287332425) (lf 693636808134836246) (lf 53332287332425) (lf 53332287332425)) (lf 2056379) (lf 8265123224305089069100))) (node (node (node (lf 581639) (lf 1135024762163740726) (lf 581639) (lf 581639)) (node (lf 31339638464533) (lf 1022438072832983078) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332690018337) (lf 114354578489376) (lf 53332690018337) (lf 53332690018337)) (lf 3244369)) (node (node (lf 14026940557) (lf 126458467762266) (lf 14026940557) (lf 14026940557)) (node (lf 12752191664) (lf 7231790286609372577804) (lf 12752191664) (lf 12752191664)) (node (lf 9150666052579048063144) (lf 118759604551736) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 1035926879402246196)) (node (node (lf 14765211796) (lf 9298167939321234718810) (lf 14765211796) (lf 14765211796)) (node (lf 12396716473473078722576) (lf 990869989521588238) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 1085498367919587536) (lf 1117018060974129252)) (node (node (lf 3825606697) (lf 1022421578950361108) (lf 3825606697) (lf 3825606697)) (node (lf 1008925627905540248) (lf 999881586956828694) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1148555360443678910) (lf 1144013269854765108))) (node (node (node (lf 1187973) (lf 126456320278586) (lf 1187973) (lf 1187973)) (node (lf 66524279136309) (lf 1022435875017654328) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876195) (lf 14496235552) (lf 1876195) (lf 1876195)) (lf 3514795)) (node (node (lf 1220629) (lf 138553901154406) (lf 1220629) (lf 1220629)) (node (lf 125357748953220) (lf 8191237151226128269324) (lf 125357748953220) (lf 125357748953220)) (node (lf 2056431) (lf 8560262132181328658494) (lf 2056431) (lf 2056431)) (lf 102263507550266)) (node (node (lf 4228079631) (lf 9371981940512506298464) (lf 4228079631) (lf 4228079631)) (node (lf 51133264076821) (lf 8191345238716696985614) (lf 51133264076821) (lf 51133264076821)) (lf 1126035161941164210) (lf 8043591158634331406380)) (node (node (lf 11611234467) (lf 1022435872735952918) (lf 11611234467) (lf 11611234467)) (node (lf 122610245001371) (lf 7969849206241004863510) (lf 122610245001371) (lf 122610245001371)) (lf 3293453) (lf 963869282075836468))) (node (node (node (lf 11476770955) (lf 8265123232001670463546) (lf 11476770955) (lf 11476770955)) (node (lf 105015911276699) (lf 15235317828) (lf 105015911276699) (lf 105015911276699)) (node (lf 1612349146718330918) (lf 855774093315112996) (lf 1612349146718330918) (lf 1612349146718330918)) (lf 3506545)) (node (node (lf 1677910037) (lf 1080983764853276756) (lf 1677910037) (lf 1677910037)) (node (lf 7047028805) (lf 7305586271203111387150) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 118761215164496) (lf 8389500973) (lf 8389500973)) (lf 16644104312)) (node (node (lf 8338730055520019054755) (lf 9372081032898448162936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 135804250415255) (lf 7674584206371291693076) (lf 135804250415255) (lf 135804250415255)) (lf 16577781975) (lf 9371783753541599313964)) (node (node (lf 130304007577741) (lf 124805710135328) (lf 130304007577741) (lf 130304007577741)) (node (lf 8389369941) (lf 84666422132762) (lf 8389369941) (lf 8389369941)) (lf 3440943) (lf 9371954894725486215220))))))
set_option maxRecDepth 524288 in
private def p22783 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b962ab85530dc6267445646bf8dca0a3c35f48ad8a9622b42c9853d156a350a2eac5d500a926a61d680e30c8f191c2f0c6870bc126763718557017e0d0c4ce45d98bb2355410e477b851e1dea3bfc769051e1dfa1d6c2fd07592676233899d133119263248681134b17bc0b8499d8b3a0b7c2048a81065a2ab2456c4670b3a22b405f834305be10245568a81065a2662456c53d097622b41dd845307621ea46a880430082275c4d289d9041e26724d2c041147226946e389a89473275c51c8dc7041e294251cc20f1495275e022804313ae28e45208dc786da1bba47cc3ff11f122b64568ab58082011455a48ad8b3a166c03983b7085310a4558859b115a35666ac840d081e22e26acc8cf083222ba456c59d117616742cd88c70827104c4564c7f98fe0fbc1f9890a98ff24fc1fc8902956b291c4d7820f14ad1ea61dd8683868601ca305c6830c151df635488ea8ec7198c30f47418d0e1762354c8c5083222da2a9c5570dc6154c2a584df0a8214fc2c88dcd03a60304354876300e63564023848d0e821d3a354c6a90ec700cc01a8ab5145611a454046d185220a3c34d46a98182152c2c881d31b9a166c2a984df0b3e01cc6ac8015008e12341358223056a1aa43a086e50ea61afc36886ad03060a3c1508c7e8e832ad4523847d151d155e37185530a96137c6e78557095e150429f84710b2211cc0e980c1006a01cc00a86a983a609ac11181948aaf1b8c26f85570d52074c25d85408dc7152c26f84b90a7e1af618a858e8d53155c6e786e30d52167c53982290d791b8e2ab8dcf09d2137c2cf854511ae29cc35e80bf040e09ac371877d0f951b8e14787628d7b09ac35e8d430dc20a3c35d46bd8dc60a3c35e45579b9e152c2c884bb0972155a354c7410e8636f22abca730d52155c146828f100e1ea2354c59f1b8e0b022abc55709d21d8c12680310d521d0c6e846a9852200c440386a91ba336f4160480784460b023b1c6bd100e1aec14880731b7a1d8c04a82069b9f155c2a5859f1b9a12bc539826f0b26299408d824d139a08f440387cb05820a4411187629b9b152c2c78dcb823a16423bec2930ef937264fd814513d1371e37186e11b7937162f985d09b87349430445d58baa038c33a85e49ae301546b8864a8c7f174c340863e844b089403945f58d0217d23a2c7450e8e01ca6e0c0bb00e524561f989149b7f04740394dbd8452089c039427984f2188c1e94dbb8242352469646238c4618b432b4db98b3615ec28f85be9b6f0a842d84283850616fa321c6830c8536d608e81d31b6703040394db18c5a188a331c67d0cc535f62688d7d0c3d36be15082749b5b0a7c13a4dab881a0f2a6d4c12108220f3a6d3c4e50ab20f9a6d2c0ef04b5365e05c809c8b4f14142d34d15862601ca144c59f1a2a0a2468b8233046a365a6d1cd7100a934562cf84eb03ca079c68a4da18bde185634086148c33196430c468f8a261a3a141c551050519be33784d08b5314742de4401880216a26cfc57d0b7936562cf855d046608d46ca83e89b170c746c5468f8b8e16b2336c66d0c851936347864c8fd714646a0465d8a3a170a327c56b0fd5171e34885c70c9e0f322e4c5c90cb935ce02a8d7304c90f0606980fa850f167c14343bd87320dba1c9c3bd00de0f021c6c3930a9e0e326cec519055616ba336c6830d25069e2308465034d19ae33685ac8b9b173433584d09b3719b46a046558b9219526ccc59f05111a2e345864e9b2f0c846cac31f00490d2e2d6834b0c9d364e28982af0b6536462318465004918ee33e863a9b1f1a3433b4d8d87e60f2a6c5c6910b8e193c1fb83ca9ab7144c2d7460388be142c6ad45cb8b96180a330c6830cc136260ee82149b0f076410d82149b0b138c26982029b07138c26f82829b0316d46bb82149aff13443298d7d8cfa19ba6bdc1dd04f935e608b80f28c73193434786388c0319f43004d778c0219f434a40f58142027c00c806701e935d606580ea834b01140d2426384c601546b9c6171ae319d42ea4d6f858a0baa241c0450906069a6b6c033038a05dc0cc4d6b808a071c0d240d186a20f8a067c0d1019e157a6b4c3090691359e2a8855d071535961b983790abd358e018811900e5354e242830d1aa5121e230848709d935860bb81969abb011c6ae4d5f8522186a62ac453068d31460e381c50405313e62782f505e63142627cc5505f6313a6aec2cb05d1356e2cf81e109d9354e0228d529ab301140e480728003001c00081bb0309355e1ef84ec9aab1a1c3024d538352008c1764d51808e0c340394d4f98d2149462d45f38d0e17ca6a6c1c5008a05dc0d44d4b808a071c0d546338d0a18ca13bc2771a9318842e486550799351e2cc85090b4d35162cc84070b51350e136826f00e5350615685b49a7f0c5c0394d3d80ce0efa69dc27d1a4e16ba69ccd2b08950d2e2e38690868b0d14035834a897f12fc1f44d1f8b3e347a69bc22d04a134d622f84709a6709ac1264d318b3210142d44d2f8622163a696c12104f934ae346865a9a5316642d4461b84ee186c2e386910b61349e3488d258d16186a691c5990b4d34862cf82829a3f07841434d1d82420f3268dc31d0a0214640ec85af0cdb1344348868b0cd9346609082788d1b1a3c3464d1787ce15741444d1587ce12fe1ab8359004912f625e8071097d) (q (ReplayFast.packedGroup 6 0x21e4744c1210ccd3a1e2b687d89d0b09ac2c94e83822603ca740c22d1b3139fe32b86551b621a5c69684cd1a8139f60c984729bdf167c2bc826b045a37bc12681351b3139ee11682848b8f171c2d84e7981de0e741b74e7783ce0a1a73ac493091939ce14f812104fa133c6d44bdf828a05245ef4e718c4e178c0704e6f81f60f0406a82849cdb15842b589209933068464c43bd81de0ef2735c623079d39a627582069ccf03bc1b74e65822e03e2731c1dd0cf9398626984db0505397e0f28d209cbb019c1a74e5b845a093272cc5e10ba1395e0c98e558a1611e2729c067078d394628685a49c9f07846904e4d8caa392e34b85b09c9302140504e478316080a722c2af0b61390e201845685930b2416c4e418af6147c2de4e3f84d61642336c66d06dd38f6249858e9c7704ac6cc4e3982f60652144c12b051138de28f857b06160c642454e3585d2008c0d24e33828a2f92718c137018538be0e581a49c5b1a2c1e54e2b8a121692714c30b061a163a713cc5f18ae0dac5e14471896a11c2712c5091a69388e2c883190b2538860698e1f822a03ca70ec1d70981386e0f08d989c27384c3204e198106028270bcc6918be161461c4e158d22384e34587a89a2f345c68945e981e217a42e74e118af20edc2c94e0f8106365a706c0830139382e2ba85bc9b570fbc18e8daa9c130fbc6ff4e078a12381620285a49c0702ec04f4e0187420fb42254dff863a0f2a6fecb2f029e2c2a6fdc1cd033937e60ea84c09beb088410f80729b7700840794d8d81a603ca6c3c31d079d181e02a860704390d561c6838b06aa03ca69dc1d5098934de05c809e9a2f330c2c28d0c98ef0b141764c55821a098a3d4c31d1b191aae63b86aa8d0f00fc6fa468583b637e2043c041010d1a061a087a88cfb0a7c6dd44bf8b3a12fa238c45f08e110062ce84008507166c141467b8b3e345a33ac2a11a7519ce2838d368ce314546c340f5808603d2333c29d1af5197e18a8c5481c300a407041878056061a0c2c02b03090b5e01682d68123009c04840f1807603c20d1c03d0345039601480e4831300ac0c440e38052038a171c03f05c50b8601f82e08c6319d431845f78cea17da2eec6750bb918de33a86368c6b1a0433345eb8d0217aa2f1c6810bc518b634086348c1f18b4307463d8cbe18f2337c67d0cdd19a633e867a8cb31964334462b8cb218aa303c6590c0d17ee32c85fa8c5f1a1c31746258d0e18922fcc6850bf1134633984d08baf19c426840558bae01522e8c5d100a9173e2e780549baf118c6eb4d79808635e2635c59b18d526762cd899c9b2f01046cb44298b3210a232ec59b0cb9169e2cc85a68b53166c2d44d9f8b36367a241c1c7090507160e281a49aeb00c46ba4d6f808e35ba1e0c043078103462ce80d09ac307146b04d538396354a0d4c045035106b602281ac85db011c17642eb808e0baa174c04705d10bbe02382ee8b83166c2e045bf8b3616fa2e1c59b0b8516f62cd85bc8b8b166c2e241ab808a06aa0cbc033032d0f962ce83e487c716741f1428b8b3e0a2a1f4c59d07d10f862ce83e087cf16741f3417f88ca05fa168c46305a1028602080a08923118424840f7808603da07dc04301f503e602180f8813f010404f409d8082027204bc02f012d03ae01880ea81e7010c079447388be11ca23bc45f08ed123e230848e891b1184246448b88c2122a0cac03303290676019819c833300cc0cc419b8066066a16cc03505b10b7601a82dc85b700d416d42df806a0b7a142c59f050911d622f847488f3117c23c45a58b3216925dbc033176d155e28185569b4f16746d341a7808a069a6fcc2910242352468c4df783e607bc5694df585ea0cfa04dc147166d021e04d8085010e13b26f9cc0f1866051c59a4df196ce051c6164def89ce079c0f2855f1bdb0d4c1aa80249bd73114666844919a137a62738de89353042c01689a89bd313940468d909bcf050c09f807d012d37962a6858e9bc712bc2c74de1850213b26efc0470719377628b85b49a5f2d2c1078c9888e334bc2384ddb919a103c4624dd993ae11726ebc30b06220b424ebc3b913ad300e08b81150b252ede02d801503312c8e5918bb702b2300a6eacc07177a05645944dd3806200cc5288dd298ef1a7414e869e9497145c63b46ab8d561a7434f8517034207745254dd38e0200d42ab8dd30ad21aea359c6b31ba715b43804c77834211fa372c4610dc931ae2ba899c978f31dc5e3825518d537460ee82748dcb12ac2bb86e49b9f086410a4dcd8956146c2a04dc7883216b26e2c031005e0034005814302760f6409849a986c226a2371c03100661b8a6d6c2370abd35560ee8dac9a6f088c1054ab5806200cc5284a81806200cc69b4a5184d6094a525c47f0ec609d2520c4e30a8928e6300861e93d311a455949d98362290a4cec51d0b7d1b9628d848c8c7318e4197463f8af20ec42c7455788be12bc2384429885218fc2ab46e384d6093a31fc5690e01174e34085d300a90cfe19f863f00a9154e02a8dc50309152e08a80728853154c372899d09be1514371859d0b36152c1148dbd1a86164c1db83bb085117a634285e893af0eec039499d933a16344eb85550086011c2a583910dde2a941b58a8e93af010c4f4499d80861b2c4f4899d04aa29924cec045148d22b64f48255148d) (ReplayFast.packedGroup 6 0x8244de82069def14945054a979366042c506490f8932243a53ec23d0212038248dc46114fa0b5448d4a7d8936125c16a8918900b117c23088019002201424c880294f729ec53e82fb152d276677b89d9144d3cd61208e86938b043c08389c498a3139c230846518a206a230bcda30b0a185c1324f1981563ae603c8090937b117c2328eb89023046c1e3480d902220324dacf19137a08ec4da4f19847a08fc50f4ef7837a06dc50c4ec3805a00ac5104a7b86060bfc53d455382ea154a508ca110ba12a7e05580b313212a562e985d10bb629762f08ec29423178407249c38492255a4d1c03d0072268a4e0c9c114a606cc52149c1838206dc516437786160dda4dbc9b7141a284421e8a0a936f26dc548843f152926de2248441153d236e23089c9138626e44db8525138211f446d4a5b819226a24adc4f11ded246e22f84611242244e48984951235204624a881092af117c2328f1892ab255c4aa849b12b5255e24b849912ad262e52e8a5b0652262a503c469140d3cce01f803b13b53cc605886069e5f15342ac846108c60bac1c84f2d95662a8c2c28a629e433cb45078f2114193cb67968449088e2a72796ca93088a2a42795c45f08ca07440cc4f2994fe0d845514f27940e0d845064f258cb201521bbc46108c60ddc1764f2395462a642248a149e43110c5054f1f88be118402e805b09813c6e05f83468d7b153418b86bc9c5315347144f19839e0662544c5ab1ab222ea4f1ca89153e0dac4f14ec188be11846b8c06f00da13026b6c3170a7a0d3a6a9c129024a00921c1c03b07062c2a63bcd71074d1cf60be82368e2335b478c86fd8a1634d2244c1171d81121618583c2870700f459a803f16a226bc4d68383022e0df418580f700423b8c24482ec87133b8c0794383807a2cd401f8b51135e26b438883830712157c771817d090a06a403680f2890b00fc5a889ad135e0e247718b5d007a2cd42428f1b16ce1bf42c28e1f16791c4601e8b35007e2d443888489135a26bc390cee301f51c465ae803d166a00fc5a88c77169a3c7c6a68d53166211dc5b384690e221c841cd873c9e3f354c78f81150b2d3c7e07b8d53003e165c78ec1c903513c6e24284890b1d35d60898d749e3305dc0ca4e5f8466397a717c4911c5e122a73bc47903a234d2097c12f1ced3c5e06082bc9e2b14ec29a84ec9b2b15746ca44bf89d607940f384be9e270ac432e4f1184461502787cf0f0b2e0ee41dd85499b7a151e2a484d30a8d3c3e1a184530682350c2cb45c5884e1712786c11501f13c2e1588e969b2b0fa41908d949e130d441c549a58ba62692068c42101a13c1e253851b0a7d3c1628e8d9e9e07108c2de4f0183a2067277fc31305bd3bf6305864304b20dbc12e83970b253bee28984f50676149a77cc1db04e93bde289849b1dd616ba77ac1d109813bce2a8824a9ddf3bbc34a4ef18462039c12641e38416081c0c581e300493bbe33485289ddb153c2ca4d8f9b1e16b273ec50b1cf93bae6c785268c1f292c0d086650c1e096a773cee71af11e7e3cf8eeb0f1e0fc43cb4eeb87da0fec3d04ee98976374c039479f8f221e7c1fa87a49dcf035406b85878b0e157a772c0f71dc7035c06a855e9d2b130474a84c69dc308cc0f28d989dbf038413085e78c32179a298c0ab004e00ec06385d4809f14dc29884ec8097014c027804b0c920e9a76ec50309853b6e22a85449db311246864ed7898a01b41e2434f81820d3a76ac06707893b4e05f834c8f3b0c34177478d8f3a0e841ce878c8f3b1e541cc879c9a2714946894ed185f2174a767c267056d12de16f82d9077e0f0c00b84b713ad3ace05b8eb29d9b11bc16d4ecb81b2157a764c17b03313b1e22a83be9d8b11bc2634ec381c200140484ec186fa03da75fc58d04e13af62ed80909d770324071407b80f602dc04e4d279a4e09d275cc1cd03313ade1f885c7881e171a68ac0351a290cfe180844901660cfa75ac46f05bd3ace03d809696fb00a4016802b16f93a3602a865909493a2e2a8855d071d31de1838c769d0f05d40c24d2b83f6065a4a6c5b31a561132472c94d11ca101474388e2929b23942018e8d086223941ec840507aa253447085651cdb39b4491494d8af2167c1168d9909ce157a472c8e51d1a2534203842e929b3a2c4a64eb182b22c82757c22d1a46136c6cc4e8d9cc23a341ec8ead85620a14143855109c616fa1d4cda30c960ea2499cead11e60e844994ead873a0e644904ea581a603da744c0ef04b134660ee8d1891cb23947528e889d5714346914ea5880e3a926c0c5191b013aa618c84c69d4f133c13e4ea5879210ba750c2a70b613a261e48ea091cb20bc1e488e51cc23a241f58ea49d13195c6d88e89079223944308e61856239846914d2d854607746964ea5879a04844304ea38326094273fc29f1cfd3a8674588e29b4b06846d24e8b9d16230274fc26b05660aea74ece9d105d3a2e4178e8b1d3b0ab46c585b09d230ec47484e8b9d163a6e2b589249d173a2c7434e998562360e2e085c30aa2360a74bc5750b813a2e73688e507d620bc2ba8e8f0b820e5c1588409076237fc32886570c8636c47338e8a9d2b15dc2484e938aee3a12472c8e511813a462bc8e8491cb238c746882f1b161fac4724e8d8812113c74688e29d1f15d47424e8d9cda15d47428e869d17))) (q (ReplayFast.packedGroup 6 0x40ee1738490a0730c3c1a6503780b203aa6bfc5171afd40d6095842aa067074c6b1503180ce08aa1a5c513069504b611a812d05093eee1118fbaa05f1014282481d855a20723b1c6670ec6292a813c503204d175e69e839489f713ec2eb502d88c212f4559502b854e3be2777c21b1ddd40a628c834b883a0d2a813c4a70a81409611182bca047138c10350218a0634d280fc507040d4076278866ea03704fc0a1807d0261406603d813aa02f117c6b0824a9a330a8c68c4f6f9ede13847fd501599a233642c28cb8a02313848085013884e3c12282c5050b49082e61e820aa0230d4421383e8a01f00cc01882508b8b15f42e2434b86961ea2806c6550f51402e62f8bf3028a3092457c41f115d4026467841d1175401e5a18155188940166688cc906c22e32801c30d07190e3e1c7838d06a60baa800c57d084e17027ffcc5f1ffb2d740a68bf29ff7109c6cf4c49968e2f840a68c489ff30c3c16f4ff785aa22121e8c12107a13f7e28f848a987f0c4416f4c3d806a00cc23c420b9fbe082a564cac9187e0ca461e4ff5823203aa7f9c12b02813fc6272855e9fdf042c2af44b5896a0b627f6c06f06913fae1fa83cc9fd30c0c2e94fe78f5612543d64fe58aee122a2cac5510b293f8e0228047092139f60d086709cef047c70d44758a1611d26d6c021004636b20c5c321063e042c012818b049536561a8855e82ff08bc0bf4c658a3e15ec2464c37819a03aa5e0c31105b10f461f983d084f3048413c4b2d98ca2cb40b38bc082ff077c0bf4bd19cee04c25bcc033005e0802105c479041611ca5a0ce57041639f258fc02102612c76765813095f302f404b4af782660822576cb1f1766059c6214acd96522ef40b38c6095872b0c57c8bda958705440a68b40846308c461b8bb102ce2c72118c23117a2055457b497d96d22de40b38aec92e72b3455b8167158512fe25f8d951b3125a64be8969092e25ca4bbc49b12ed3f86334852c87a30c741e84c418aee12325ecc143017a379a59fcb3f188205345ec4fdf831e0092163c2c705b13f760a18fdb823603aa173c04705ce00927ecc07107853f5e24a897a9fab045c07b4fd38932259a167c2cf06b53f466b38d79072939de00e835a851712fc6ca828a9c5b11e473b81949b8f371c20c8e2d0d213f3e1118fcd8a0e15127e5c1dd0342183612b82150c021832723c1df1c8d3f2614f883c9f8f124c29440859c3202840428d989f8b051c5a14fc39e1a03e4089824c9f83100c59dc3e11aa60f8c1f28359064200921f0c357063e0f82166c023059a2cea0bfc18b02fd3efe23087151b21386e1168e1a9f7b3ef42ae83e09f7b0f941f083570496062c6a94fbb8a0e07841014fb983ae131a777c51309e2356c24d8eee9f6f141428687929f6b15d42df4fb388060a22341c3410d053e7e20e88fe9df30a3477c490f8936243a774c4b91dd112de18884b68bf706dc2fd424582320912001c03f0005314626a8c509dbf042476f433f821e0cfa298c1010a613b5e18c8ed69677147c59d4f9983aa3e7a7cac1091f313e2e1878f949ef3074c7bc4f3b82123cea79ac1b11e69239620588e49e9f105c3f54e7f883a39fa7a1c1cf1e853c1e0898f4e9d8b07447624ebf83ae3afa743c1b11d0d287626a8a1c9c5f140c7834d2b839a34aa6b7c1c703510e0e01c83828853135c21441c582ee0712183c3071add35860198d60967715ec7174231829a054459d410b84623e2a071c10b01c53ec62ba85a885070ac41414faf86320f1a6dfc1d31b7d3eb616d801d012d3eae0e681949f530c5c29e81d5098d3e9e18a83c29f4b01c403581fb1a56006c04b4fa3807604142e94fa19a6a065a7cfc53903fa08aa7cec0bb1c193ad61898eb49f3704442e94f99847e03927cbc52306913e5601a80bf00e6005c16d4f938af20e527c8c0bf012d34fe0ea8d3e9f1f022c04484ec95f3055457c4f8d8182075429e822a9f1708bc0124f89817e050a7c3c023032d3e1605d83469b8704b4012427584b6370c13a4f838afa26727c0c127024636427bfc0b9010d3df62a785928717118c23085590a9a0e2c7bdc30905d53de60e782009dab01ac76a4f7787ca0f9c1a884309eeb08b46994f738956165a7b8c46308be0b6a7b7c351084e0f827b6c50308e53b2e06d8eca9ed700b417d8da29ed30c2c0394f678b16033a7b2c52306893d8e0108f6284170c4c16c42018402136c1054f6386fa0ba275fc11d1d7d3d8618682ea9ebf04742c6831907853d7618682e89eb70b1418382d89eb30c441df4f5783ae01ca7aac4af0a0615027a9c30b05d13d462f681709e9f032c07b4ed1807e3b427a6c00d002601ca7a5c17b046d3d26005801100e53d1e121855e94bb1d0452e45e78bce03927a2c2c705b53d0e12181989e83075c261424581d609142af4687837600ac08680b30d0d01fe03f808109d93cfe1bd8c7e9d9b0c4c76645d58052175263fc1171d4923e679f8c7f07fa23e279fc3f718fd3cf605f8081012d3cee064823f01c13ce6033806f068d3b161898ec48c8f045c1bd80f68c33015430c82608bf700f417c847d00aa17ec0d140e381c6191c1d34d3d81a635e231bc06b1a790b860d88175030d000e31b8da300060b8269fc0c11a7d3cde18b834894b30dac4f24a1d89ce3cda4dac9b5143a296412089ba9e6f) (q (ReplayFast.packedGroup 6 0x3f3c2a2909f04320ad41288f231a42183422e81390f5629a4510889903ea25ec42a81a1130d226653482911132159443947ab88be1ecc2b487aa8c1b1e9c4af8889108e076c28b81a1053a1832363c5710d8d43fe18c90faa1fb075c86050fb83aa3682872c45f08c243943d54a2388be11948664a21944626141948a20a1f328040f78a04a1c31dfc87088148eff1dfc14982910fa143d622f846103ae43d287bc4dd09aa1512534c98d14d20ca453550f58626130a879c45f08c60b72794cf291395273e4f2814513ed267e4e7899f029a27aa878c1c7034d43be2308465044e06a2876c54d0b2543ae29e82c0844b117c2328033039a08940cb42ed88c2118c1be82ec946b28642348a34a1d30f6421750e78b0a098a872c7b1092e1eb23abc753092e1d5a871c91f092e24a27ebcf811b31281e50389fc92e33f5c4b850e192e2060c3d950db88be118486d50df8ab6093286ec02b03762692868c46508c6434286dc809092a203a86cca2914aa07c44cb50d78396069a86ac45f08c2434e035806909813d8623084631ec13f4e2308fd2a1a3354c6d34fe788be11847f34f7186223dc27e9cfd3093612544bc4fd388be11847e9896ea19f149452a50cd839a065a77bca131dee2802865c1830f5d43260c18a28a18f125c81650c58b260c646fc50c3863213021a6c315069942f685e88caa1830c5c6d050bf89b6138c2a045c1884a170285ec565121942ee18a8683078d370618a8dc0a173159446550b798c6340c2208d0ea16b318c68584491a0542ce223844519fd3c0e2ba8f02a16312e425d8072a15f016402e83c6a15b125442f50ab80b201741e14fe38a3e15ec7f150a99be231a27b1c4ab1fc912261858f6309111bee0e481a4872b010c02383948df31bec37c80249fa315447e84e8381963a0a7b4c0471ed1429e82882b687a704841e9903da07a195a852c5171471428e0e9822a9fe3108c7e04fef828e2d22265c4190996112c13e8691099a16d2272c30905d909d607782748993167427283211fdd0cd62ce8ff107d1082e1ab835909b2082a198c33509920cc26d0c46108be130a693cda102e116be69385ae89f7076c27d50a1892212341658f5c94730a746aa81a11472085284fc1d1032d42765ee814d16850a0e28e82829c9b01f40124d959c9a0f3a4b0c59d1b2924e62b28961073224e284dcd59118d082e190820aa1332c9c0b28bbaa12f10344624cf385aa33ca84acb3d17a6053461c4553807a154a849c12107a53c462838f10a12318046c4508f81820d1a846c8830532210a41cc83910d1422e20e841f11d9422615a8546a10f04340b88da104c120e614c8838a10b0a6441d50838a2622924cec2b1133942062018458a0ff0e6449b4d5f854e357a31cc4f107da0b5418e87a9067618e22d9c5130b653c9606083488a7314e427649218a3a3c0a48cc37b0725244e2fb86289223244449084971231243e487891292db126424a896c88e314742ba847089473c94251507d884a367c2698db6a03f144c20f85ac9f1f0c2c1764db58446407a238c503095e3d546f184710a7e36d42c84b1d9f1e2c72041c083026141ee622814720f301ec5a14f57862e3d5a83bcb65029a2fea2a9c1b10aa541d607c80f30af23b8a839ccad170a0d84654507181d604ea837c0c70ba941b618e866ea05b117c81650178ab6405a7a1c17b1e8514be27a833b0c7619a483581f30a5d41ae18e83ef066541a624b896aa0cf07746be8d54a0cb0b041118de68c8b172c3225063862a0d1a7efc57b1fbd418608f813a9fb33f64138505d851a1eca782c22b058138960378e249c030734160465b8cb63802753c29f04f939e614f814504f914262848c3c9ce705445fb4e5380d6394a712c06706910e262cd857d0abe0e546b381170711381e16984931c4938162128f049b6f101c2d2444b9a4a1a2c2254daf873a23d26d4c21b1a6b0cec27a852c92b7144c29344cf8aca22a2225cea707a50a662b2856111520a6426782a10896356c348868b117b0c741f78da8899f351c6a2905c88970a64225840f1b6e1a44692868b07de39ca225cd29080e169c48442998896381470388bd1c560fac28482a11ab61a4469286950cd218ec28985a109ea0cec293852d092634d4169832f066a133c056827d1b5e07cc75c85df0c56159c14c48bd85420cec4ad88bc9c0f112c2d388c09c0b112c2b18d471a8a24ea478c4070a09112e703840508020a848308d5b20ba1a4c3219063023e112c70284d907ce0f941a8840b0ac639e4478444b8542356c34b85c920ba0e8420b844aa0c70a846ad86911a4a199a830d02f20bf1594452505d8aca241e2b1890688970fe419d844a9c2b38542da505ba04e353282cc0ef125d415e20e8e7f079d24262b28908899736c434c86210caa10642da84cb07a538262078e08a0ab09c4030811917b1412e827811d08ad4126210840320964122829c4d909c21502828c06900ce09c2827c4571f4e1162826c1f703fa13b2825c0c108b14126210840308ae11641d78348a08f09240a1504585660af22bfc2b3057112b66b582c0891703347ed42e5895a15fc28d82e5091540961599024a02340447fd4e138836384a1cdc39b1ccf106c7335037802640da821c0d501f541062838540a07f0c5c78d50278a36409a81ecdb10ccd) (ReplayFast.packedGroup 6 0x19d434f85630dad1a7e36f86cd05560a64373869f1dde1b8233ac0310da22a047558ab50a3200bc35886d50dd2076483086749c9b07d46524c3d806600d461e847709de3f1a6cecd9d0066320a6cec02f006637da38bc06100c61c0638b82710e011c5e0188033047608f45c04701806200cc63e824117111b7e2d386d18d9a1c0234ecd9d0d391b363668a810ada1b42366c6cd0ad61b7a366c56d0da215ac3668ab505321c5a368c56b0d6d146e28d8f628b5f0a442d7468d806200cc52886d08d131a2434684171d4138a634a866912b525ae01d896a9b8f101c018802f0285345618e83f71b8d17a601d85e889331264398427b8242076c14884111a9209ea553c16102b22efa550cb2b02ba2bd254fcc011d622ed2544c031005e04ea375c3ed0cf91b8637085090dd51b5e36785090dad13de27b84ff0d4d29fe20e86f094bf15342ac8a5f072129a626e84d521621502533c9ad1429297e1848f2e935b26b405580a71302380c54f49ad814e01ec4d649dd88c2118c7bd495f862e257a4d3c9a7029a277252cc2f51b4528f617c8da2947303942f08f50946f117c23289c11a56276251ac971134127be0e081b9037e289c4e18a6093c7117c230849b09321cca4efc2f71349276e087810113bd268601f803d146d1f063e08a869337043452f41a7835e069c4ec4979919615943f1480d95422964545480588c2201440686d90936202a406c461101a20124bac4dd08be135423084bd21f615124b5c0ff20dd257e22f846112bd259e17b8f9a92bf14f46fc4955a1e629fa3e0ca9d06d627823adc7c10fba0a443ad44139566433c54c436d954e2a1c1b689e086d3104c544436793c625541b3836913b52556542836d13bd247e02180d310792246741839085db0c2c176484f8a9a156402180470721213626a85a49093232c22f846112a91396230846309c920f62328463005e393203cc079015a0242407c07701211eb601e81b70ba1001e00380908eff156c12689bc8ee30bc487d8a7a8ea707d474346db89ba135487790d70a811b6624b849511c106b63a98145028e266a0c0c1ad03020b020d6c1ad0db21b6c0c0854d0ab6117c23287710b22164c3ab81d50972088c1148073032e046c12589b50f7d1dc626a8d2310aa117c0c0855b08ca29c43bf8223044e1dc40cb829304961efa3bfc461109a117c42490c710a51d5e2a6845f08c243142c8475393a205644d047518efe226c82e88148aff135469141ad88c211940d68a450afe068423087510ea606a22bfc57f08c211940d68757148915fe0c082730afe1354691854d03021eb42c8859306320774139846108ca06b42ad845f043237e41118a230496203c28b81a11472438450c480f88be11844b38571101d1eb6230883d12d615943d6483d88c211940d68a448eaf068442f46c78aca24aa0c0c181156625c40c084dd09ce117c26a846111221b1c2a089ef12ea213c13581a112ae2864101883c8d8f224412e84e70ab6118410c82b51a421d5c3638975109e225428b829d1f951b1e0e9895f023a09c426a8d230302137422f853f0452374c18a8dbd0d8e1d123abc1d312be04740c084dd0ab6117c26a846104d6403c4f7853f04520c546de87570e8922467e9826b21b6119422f826d03321354691891f09ce156c2308979056a3484538828f215a22424bcc4e709aa080c7f3897905262922519c1a1146925e610d8fe692bf06042a6858f12be28ca4b5c9790342214a4afc46508be060426a84dd0a82089c11181970ab6139c15a8d210b4e14fc2a6858f14522acc872895f14e207d44cb896b21c209a47c587b0946727bc55949b3936628224f7cfd308be1184470906912e926ce4ff847d142525664ac8ab292e311842328f1c92d715944b7495f88be1184871891692b3291423e8a8c8ea71b6c0d08752923f117c230897091333c9c4d947b1956629fc2348a288f4f281c50947299396296c4fc460d94b627ba0c0c1810c1a09ac795845f08c21ca470e8f1f09ce135469182030f4e1ec4538483d92d6432c40947b188be1ec23d3c0650353139c2ad8fd683031ca478f90d503ae3b0468a860d04d63cac761845f08c23874714831705e21e9c21a858d08ca06a4273855b09aa0ad46908d23107a28f451d8a37143228cc4ff8a31007e043c0598899123e060414e889a923f0a743e84181851e22440c089a4913321543df828f104920f626a8d2308be20f4424856910a920f626a8d230342156c2738d2108c225ec407885f051e0a7453347298c1a1354394870704de08a44af47ad923e068441e47298c1a12e42c6846108ca075c0d48f610f5a118402186db0ea63cbc0d08729147a27541b58a368f5b183413787a709ba13542a2834312bd1e9e306846108ca075c0d487ad04d63cac3d3889912b229e422f8461062e387429e820d14a9257e6918ee892b3118423281d7035229123d3c55b08be11844af8959108e1ffc0d08a3314320a740c188891c9e1e9a3d6c60d09ce135413582b51e56080c3d6846108ca075c0d48a6903422912534c45f1092183427384d504d60ad479587bf040628a40c187708f5b117c2308967101e43243d648998c1a163479147b1a1c228a23d5c7b10aca1e62306c46108be12f40eb90c1098601bc13885a7063243d423281a904ba1374273855b09aa)))) (q (q (ReplayFast.packedGroup 6 0x6fc4d2431f863e13223ffc19704ce38020e5cd451a8e072c73087ff125215bc4b747ff9a8e15947308563122d072e61e8d291a8e169c6988e61039608b475781351a65072e3fc87ff0fde20240e58812987b351c61e41c9839206920e5c4110c7107260e481cb0b2130f6730857111b12f6610d8fe10d292e3e0378e5c849f07440eb824e96f31d7c14887c696cb092c11781a494fb031c53e4b55804e02b46d1428b82560a2a59dc45f0abd2bde544840f20192b4628584729583046c7ac42b985722af60e6824a895315dc2548590956b15c44454a89881e392a540c1110c3101fe03f809694ff386c0f0822d1d46142c0c98af694eb0ac46354331804e00b41984a698af20ec46f14a59817e0d224b3c34308b924862ba89208cdb107c077866d12cd294605e822a93af033c7ed498f84ba165a4b3c41f1a8125862c682c0923709ac160433186760cc2359c6b31c19240679a82410bee1794070487b847a3b7a005c00b14d120e60058dc08eab002c7c041a9801606a23a4c00b21a11d1600590ba8e77002c858473580163fc2264c00b09911cc60058f688517002c1454471801611c22a4c00b0a911c8600590648e37002c81d44bf801612fa38bc00b1f81062e005818a85cf002c173470780162f62382c00b16751c060058fbe8dff002c7d9468380161a0a37cc00b1f79042e005810a8deb002c6df428980160a22379c00b1aa51bc60058d3e8dd3002c78741e38016078a25bc00b096d1b9e0058dee8dc7002c6f646e18016379a36fc00b1bd11b760058df48dab002c6ec46d38016275a340c00b0d011b460058dbc8d9f002c6c846cd80163542012c00b004901ce00580728d87002c28381e28d8307cc0f78ad08d772b6c0f88c828117022c19145558ab2153c2aa87208d73002c18a8db28d6f37f40b2815317851ace05c90a68cf700fc33d46b185523692357c03f12cd1aae2ae8fd08aa700ac2a946a7886a426a327c56510710226044864e846f3dc411b46a389c24282070c0ff01c103260648a7c8d3f08b412545c18afa1702344c91b12a9038606380e08cf702cc52c46758cea3134633816b165d19d633a8ce502a62d9233ac15702aa2d2a2e4c12b0cf5168e5fb8b61029a318a27ec1471609113638384fd0de619d437a84170b461a5c2e485690e0611341fc86ec889b004c0088015002e113419d902f0df11136020804317d62d540a6844c89fb1a7c27e856d0d69168e20b87eb0d9513f634f84fd0de60ff435386dd0d561a8c14886890b451aae00b8b408d4f08b4379869f08be19d402183fd082e1a9c21886ef17ea03bc36546a792c215e42b086fe8d4b0fe438e469b808e010c1a8869a8d3f38ac381469b8af20e42346c04700860d447c9467982a6053c58346758e0e10bc53f86f31a1e0fbc378464f801607946e1454b86f63992284c11501e603e41c38ee289ef25544c7832914e901e60f980788933002c6a1447780163d5a16bc2c305e60b5a1e3c17505c2125c0d1435385f600b4059810d0ba108de08d8311078e0efc2c58f67048a0d4c16c417b8ac215ac48040658ac215b4327406385f60c0c67340618ae2245a02fc56521720e6443d40358676216a019c00b00e636fc0ea85908063002c0608d3f1b7e1642017c503095e11ca007c00b0086152a006c2b504a609340e6817b032d002e00585690a1200340078499156a1ba2007c00d0cea018402f8031005e003c019803500c6019411b8e570e8a2de40d286cf04a619cc10c829d04ba09ac7dc873518ca14547e58730846f002c019803509ee11dc23c86a705221b3c6aa861f0cd2126439d82370e6a145410d867889331584005447789321a9c23b86b10aca1a9223bc033006a11dc249850900161a3425486aa893313dc0068ab5093119e600686e30aa209ac29485bd8926164224cc00b0522003c03181a50d3619e424c869f053a15842de873a8d3f1b3c28186d2893319d4030805f00c601942918515043614a461e84930e8a1cec63284988d37002c6928d550ac21b5227bc00b006600d4277847909ed16f6019803508ee124c23c8503001615846e888e10c3e12a433186d314961d22284ca810019002e0058031001a00cc129826b0eaa159438d42378016374a006c6b3001700c4019800d14a2017c2d380631a461434115800b0d361b04357400d8d3e00348078a811a4615442698dc50b7900360058dc70a12018401a80650d761ae436183c70d6e0e84679400b80c200cc03182390016003411b8c83047e09c465c4237801608e438b400d801608e4030803100c61c045c6400b84721a7c730800d001615d469184d30b7a34a426a8599001e08dc2af83d502622a22357c02f00661b5a34ec1dd2149126634e84988d3f19d4382469d8936125c3a446758da23aac33a86d10dbe1a7c370869d006a1b9c664469d957a1b4437086df0cea1a7c35784f10d9a1b0428c8031005e00d41208ac1171e11a434e83291dd52af636886e10dbe19d434f8033006a321c373c2d50d491b8636f86750d9a1b04368869f03063672360c6c104361a6a366c6df0cea017c031822b005e00cc366869b0daf31d47268ad68d9b017c36f8063045600c40198c75170a0904652469f80be018c115850900661cd435386bb043631d46528031005e07d41208abc8ceb1b443668eab1502) (q (ReplayFast.packedGroup 6 0xba2639cc730e2306bc388888498e706ec0e18c7299270bec4d245e7847a179a647c045038e01ca5d7cbaf1821323669985511d0931d659b8c1102b22f3a5d7cc35028a2f3a35bc6b7169631340a68be49283250469347bb96361eec5d740af815e02945ac4a118052284230bc1c30c2d2e9e5d3814f18352ec662d8b5902a633723f3c01b003e04c23e8c7d10d6e1f9a58ac0b3162903fe084810701fe2ec2618cf4902612db6572880f16b12bbe194809100ee2d32565cb6d029a2bba1e7c041079d2ae67a48096956f2ae456580af01522ada565cacb014a2c9255cc0ab0166029c55c4bf998162cbc0ac8bc297b32eb40a38b0a96ef059c62c4b6f96b205345f84b6b821a04045b54b15814e2d62550caa116f52a7e1878a9e960f111c6554aff966e30d40a68bce953f02fc54f4af196ee2dbc0a68af08a1f308c57f8c5a88d711ac28745e78212179c1324aff828a2fc2234ce21027500e601c8afe83e307c42344ae98032025a570cbfd029a2d9a553c155029a2fe2550cb71029a2bca54fcf491f2128f601f8a3c9473041c51c4617860a185a1a9c5e106a52a561c280fa92930dac39242b984ce0ae24a2c411118d24ee123855e91b307ec57c4885910a23640e081b3192523664428c8d036e328a442c1b5038606fc647488182ee35aa41cc23d0529207608690dc9013045c39847fb83863fa23f4c1fb1f551aae11a86aa84f30c7413c47e7974630040a68b0e8fa31f440af814902b62bd23e8ca9f028e051457d46718f9619c40a2814b160d13ee27d8c2a8f971f2c3388aa08f972c345cf816718111eee0b38c308f5f1ebc3dd8ae9064e2b823ddc329065633da3d7ccef15ca0cb468146d785a2042a35dc6d71bee1aea3cdc5511c7d1e1605e90a28d0331d41a083430d02126411382be865f13d4334863b065e381c29344cb8242132a2d7c45f0a1613b20edc1db0b5d0eae082836b07551e0e02088388edf006404e476580522a523aec46f1f0e3b3238dc0bf061e0d1a33bc0c10a7a3cda189c17709060c4c2378d611e8a4132338c147154d173603690308a571dbc077879a81db03b46ea8145029a2c5227dcc230882302a268d06d0d2912562248c22879f02e40394375987232fc2248cbc843711bc78042159a62169c1ba8d470b9a25146a2893b06760f3c10a881d1a4613bc269849511023be430f86010cd213444a485751082145410d86711cfa14ac0cf8e75128513461e7881d042a351c1ba85cd092a220477c8db10d32169c4a28d45199224ea24ac5a706ea351c2e689451a8a24ec19d83cf1a4613bc0e58513092a21021e7c3751d561e0a1bac37503961074755837503960f3c10a881d09f50f3e6918375039613bc69483eb079e0c7428c81d920da0f2e32983ca879f0dd473081cb1a52103c203900886eb351c2e6885d06ea207410a8ef90c4219542e684d11a46134c69483eb1a8e236418e8e0b081604841e745cd8ae20852268c2150ae20dd4268881d1a8e21ac57b8d451109134640e82151a8e13446a2871a89a33be431086551c110dd640e821506ea134475584fb863a34a41f58407079619542b98a890f2113467558d450f090dd67558d470f0e0dd42b7877486eb0c7469184d31a520fac2d38eab06ea1ebc705840b1a5a04847354375863a145469184ef03ba13ea10ac3751a4613bc2d38eab042a1d7c3b2831d09a21d640ee851509f735f469644d18b4e0dd475582150eca1d7c40e81cb0a2613443ae421586ea08543ea449597b23d3a10ac375103a348c27785a7063a08540e584950a2613446aa87b689a3107470a4495a0521fa210ac3751a8e169c10a87e90ade200a10ac3751a8e085424a8d450ff512561ba856f1a8a1f8a10ac375103a348c2698d47042a1f2c3e18af70c721f442058e0a842b0c741ba881d1a8e076c10a851315ee103c3f285b3203a1a5210ac1db06ea348c2698d2907d6351c10a88091c16354c3dd42159a520cec18e8375103a348c27783eb03b6086c28a84fb09a2173431e85cb0cee0cbc10a852b05aa067c24984950fde31943f34d5583b210746cd4d53881619f269ccd390b6509f60ed827c9aa3188c6bd4d279db2341238dc57111910dd61358d2309b613642698d471a52169c2038ef106ea092c7798253045e3a147118591026a03a409c83bf058212b40ea8df91d2a1c6c36680b901190dd61358d29080e351c2d38eab1aa2093407482c106ea16442cb85791a7e0efa3ffc1c3021a1666693826486eb351c755826b1aa21ffc01182c1039a35847788d311a46135426985a70b32354c2c3831906b60dd474a4d5384d63aac6a382c1039a169c7498d3f098135462a8822f213e16426a1c1f508d311a43c34d3f80d601c41154ce7806a2182616cc1118461494616406180c21fba444c57911112506220843f19fd2226801858e903b166469184d509b6339c14d881d050e383c15d826f20ea1ada40ecd2309a60a6c7da8824854b0a94444829d108d0a96152881c904b0aa415182af104922e620a88b8915f105c45743699ab20da23c2c40f0f091a9e038806d077d0da61b486a71281207e0d0881e99e711a417f8e8c99cf0a6c15e4cc9882e16ca30dc2a70c35321e117819698eb0d0c1a084990b2e14f415f4c3d84d60aea4b7c0a1013e006c48bc0690349204e2128d9e8993) (ReplayFast.packedGroup 6 0x34120d5c7cb0ce206965d681511855026e04d81a50266026c0d2811b0356148c5ce83c3062204d43d741ab8136069409981a50136033408d80eb0aea04d42cd84870b7606ac7b8837703f23c0c6be86d683f306ac0d2809b1ee204d421584530f5d06ae04d81a5019a046c075826b034a026c2cd8575090e13b42298423035616ec066811b01d611d409a85230b22091c125855d03f211ac3d742cd8f0215ac3c54247819a091c0e8855f1b360b3c1ad846d1bc106ae0d285230356320461889c30ead06ae04d8487034a033408d80eb0a4609ac2cd857509da0ee421185bb019a046c0758591059a2c741ad8a530a16157c7a981ab040232d42488df8859b15d42c882cd14fe3bd434f44ed819a12dc81a835b0489121e0d2809b019a046c61e80ea88eb04d469442c7a13a31120fcc55f04fe2c720d5c24703a23b220d2c4ed00f6148c0d281ab098a15ec28f806d1d520e4c2118d73013613b403e859b1b3e0b1c0fc85af06461a8c0118d6a858f06947af82c0834b2b84229809b09da01f479f81a515f22a0a0d2c09b09da2b842298f3f150607e40ff81a5090e2e1a0d2c4ed013601f479f8ae10846114c0d58a8311b2166c5b785bb058e30fc5be81ff070601b42dc843505620ad43f38b1d034a03fc5338a3707ba2852163c1f90b5e0b1c23a4ae183560e4a2c3cae118d113b62768b388357026c0d5842308a6113c2c38bcf0b3615d41dc83bb00fa04c4599801305821b743834b33802616345994bcf8b0e01ec04d8f3f05621ada541cc2715c22bfc2928b008b0f06ac276c44f02850f764aa89a517720bcc5414325814e02ac55d41ab9eca148c0d5858d0d4e18dc78281ab0136166c2918319077e3b0459c858d064a16ec21582c107be31e21adc3dd17a10c962c682ba859b15d42cd8ecb04fe161c166835a83572f3c15885bb053618dc3538d7d167201ec04d807d042a15d408f859b1b3a36f46cf86fd08560f741ef81250e9231c45c381ab05a200940ef84ed03fe2c441928b591956083c64e43258a2a00d446481dd1af6187c192901c979f2ce403d8b6f81363cfc35b4b39813610ac1ec814296673b2c019841296032dbc62d4afd98722f0c12a8c32933f3c1c3e8479b8a4a33ba25bc39302360efc18c8590890b03bc30741ad835a267a19ec101021a2f4a059cbfd179e14945f8409b8a460cf45ce8393086a113c09f814102363c1c03d8485078600e471b8319062202cc04d447583f611d2059c7d11b662bf415a8d4b005a37cc854909517f206dc059433d8a4615d419e8453089e0ee41dd813f028201ec25b809b0f36016c01944b78aea163416082bb006602f42dd8011096e323a3cdc07b0a46026c05e822b0da607ec81b879b04d6092a24ecb0116720954599433d8c6e30b43538e65013e148c115834d1afa08542cd8db30fa216ec19e8319077e046c09d81f91b590cf631b809f0a461a9c11585750b0236f437e8383067a23245fc87d121522bf424e82b5060600b46389095035631546f9825517b130b62918637069a1a9c2ba859b1b4a0b047af826b1e1a275c09d807b185a36cc63a852517fa05645b34dbf8b22033c1224dad827e04ec204809303fe0f5c6d64dbd8622372c1df4c8f817a0ad4647803319ee164402d80471d2902ce08680b29b672d64611815917e100ce05e80329a23309c61681450a1e2ebc2928bfc95d734446058bc302b63132572c0a11a9d2b5e56b8aeb0a4a2b92688cd11183e053c5d64d11829238ca658c05d00b20f125a5cb4b1709026e6138db3013614946f84b9d862a114c5c9cb8f07892d2e5ce852517252c8e0a38b4a9623340c65885251a212bf65918b11028e051457e4db3984e30b40a38b588137026c6164dad81ba13b26d2c52308c2117c86184129a9f2fe46a78b19029a2eb26a7c147028a2c2a651c0b9006513f67698d0281db328c07684fd1ba9309e6a78c349653309c0a28bf4954f2ef40b28b2894932a9c5244d9f80fa025a36bc74907be1b5a6cec3d90811366e0678247032e157c011835a990f0934643825281bb156c2ac80dc9b23042c1264d7d80ba01641df46d782520f7436b855e969f02cc4d28aa7169d00e601d8038858f0c44163406d80e201b26b9c06b00ce0f0a262c319098a01b603683c2994703b45d44c7b87c2294a638ce371fbe38d46324b1f963e31ec63881bd194509c608e82709ab307541e74d53821a35ca65ac1c716c9320626a84e7041131e60fc81ff09d9232619d88c8986313542738206971713647344b6b89a6408a243ce37090d03fe5b580fe970f0c2c17744878b3631947ef8d5d090d2dfe7a68c3096eb2dfc5ba8b8b047e32025bfcb75047a08ec5bf4977851e0a4c3b9496d92da25dc4b24b7598f22e1c1208cb496d304746a94abf805200b40138abe807300fc01c40ff81fe2da40818b749aab0cec3eb4c738106030a5b1c42702612c7e63d8c729613148c23084bd1ded294e00e8b1e94932d8c0a88b089437255410089891492294c6a18a1a9aa7073c1384d2780e209c2031c2f500c52d3e17a8b4e99ef2be446c8e54992705340aa8bec81bb03743674bff88c636b25d2c15b17fd2c46588814d174902ce059830313492ee601680b319252dde0a2814f02a230725b5c10716d52c965dc8b77164931ee0e081b9037e1c4463d4cbd8046))) (q (ReplayFast.packedGroup 6 0x23e46698d090fc606340c7901b172e034c1b08bf519ea0dac7ad8cfa831f03340418ae081ff2a0c3bd84b51506047c07f8431083e09ac3c883e102521c140858d91049604cc0c783e105ba0d1423a44b595061f5c2b688cc81ff10c454184b701fe09ac092818b0df103fe541877b01fd06364988875051e1fc207fc11f150610c425b83e10e0a186c0c680ff096a2b4230dc3e105ba186c3f1886919ea1e947fb461b998e186c669835d199d21a63f18573163d1e963eb828f11991e4608f8a83204a1e9474f841f883e232c85e8565121621a46af87908f4b2a0c21890250ec21dec15282b31989107e46590bd0aca107c477477b915e233a285c945154e312207fc50b01fd1d863b087a505261dea3b0c7fd0f920a443b047a58f4a0a34443490d84d612da30dc8690c362432594d0b910fe21a41488790963f0ffc3fe47e3921621a414787e2960b07ec2354b0383863b42578c07b03552bb6604815b177d2b8e29d822314a52b86783821083bf088c2838673040e3de40ef819895bf01a41a34add9c5216ca351c5770d450a8e15782a2959b32dc64a825517ad2b2e0a7815316052b2656e8cdb19be350c6424ac387fa0fe449546178222185a55fc0bf1b3d1f962b585690ada1f924bfcd3f069d2596187830905a10c7e1258ef30aba0c7c1f3491d923a15bc4b246c78d8e25fa541c431086d24e65558aa3088a2852494c93911ee0e741cc8928887710ec85a4437886e2a0a55bc54f0b1d2a2e39d858e837b06f46794a8398c6342c21f8d0e888733842228c4c887742cc62f844318b510de21b843a94a702fc03f443b98ce11146864437886e10ec62f4165965605945df4849909240b2524c95505a628a452289b50f620b824c8c955065a0c9c4c849cf89ba13544ba853e92fb14747e6497397d22ff423e8bcc928b25140a7814d168d25165f08153160923264a8908d12a522e618c83150a8d22564aa82ff05e62a2a43fd0b9121521ae2b385650fd91c3e38782d50e591a361ec868c90b334dc35b484d99ca31342208cdc8fff1f0c2b8886a85470a8c44a47e7939e284a3e5c9590e6513b60208ca2887342dc21c8c5b0876341221cc439088e319a108cacd09da2fd40a68b5e82c30584590420d9a5e08341088b348f7704842e346338c660b8a3cdc84d0e231c4455543779c1a0b3e16783768f031e0461342cf859e41da3c0c15101651d766878e7318c51c463a488f88ce32b0c57645c787da171a265c11f0ce10a8615084ca8daf105c45c43ab85ee0eaa327c1d10eb900c618a8030878f06dc1e3452d9a1e318c0a58c288a3f30cc5e6814d166913b60a881551609134e47c8aaa898b402420b894489830d8c24244b79196193c85e44878e222c7a242ccf90f3632a223ccd051a2632ca23ac4751a022b9c1948cf488eb11d456f832715c511d6195832d19d511b613f82b288d707340fc43db90fe0fdc44342cd9b1e14b20fccc87033906960d28b29029605445d441a5980e2ef40ae8c608137026c6058bc302ba319a04dc1a5028a052c5fd4035813600d40fc83930236413c09a8f0707b607e401a811b07263e9c291809b1c82131482781351e0e34420fcc09b03f200d478382cd1a6e04d40d542cd83f2026c74b8575006a148c15a84b7059a1162118c1331a9d07e604d8e0b09ba15d401a859b1236275a01cc1f9184500d67328035046200e409b809b07b734dc0d54231813600e41188523059a11641c942318072148c1668230859f05540a88b0a8463026c70584d30b4a1384720803500f63a5c01c8523046201f415882b518f60b3c18c8df9178233da167c5750b2108c622c80ed07ca23e201cc035007201ec104c1371a9d00e61188315013600d410480391f2d08c604d80350412390429184591dae01ec5414209806a148c104831514b1082601a807b08d503fe0c6847880733b5405f8458806b399404d80351c82148c5c380ff02860e4c21a8403098a04ec29182cd1a6e2adc01c82090d6e0f6c1bb82b1056a0b3c0b88a53046217bc5e08abf0ff503fe04d8e41006a148c1c98d73098a027c23680ff150511b68278fed08b10f6e5248b2c86ef2f0c6338167165d0b3618a8f2481ff0c5422a8b92806b00d413580fe84132fc4682816716b103fe04d8e0b09a600d469185751d2e137407f8e410536148c12985911cb6074424983190982064c23782c10b9a3c946ac8209059a0ddc148883311be121445b437790be205c242885884132b0c56440ff8b36045c7724063837606d463740358136382c2698e41170e3a5c2ba85810b36148c09d8c7f08da383c0a18377156e085415882b51a9603fc2438abf046211d45618035086a0ee41dd840302e21f9c27685ed1f5638b42f08df900c62bc45ba8a7d0ffe2fba031c1710bde00e40318b4f0ff620740da8c6c806b026c74b813b18fe11b47078e41170e050c29183771c16134c271821505620ad46a5859b0aea121c23a8ac304621a9c31b8409045604941ed82091e962cec58080351aaa2324147823d11520b545654475846203fc576897d08ea08f40f4875a89db088410f8b7e890f0c441648bff178111d655b8039189e2bb44b9897d047a1d940da87ba88db148c0a183770276386463f846b85821634541437788aa0d12167c10702022dc2123c107021a2e220fccb5902c2) (q (ReplayFast.packedGroup 6 0x117c58b43ad92aa06e452781b90016270c64084d51a46139c2ad8d991e462a440a78955005a26b413589710ec228c44dc8a1f007a06c44d241b98016053c26a81391b4e1694269400b837224e4005814f0d9a050a0dcc1b9142907c64aa845f131a287c0f88a6e854b017402b83468373117c2a6858f08c20a9435e8e1d0a46257c0058137138a255401684e709aa1194103909f14aa29c41378971148a06e46c6803d14be139444c8f31041e07cc7ce898080170a940a7813b0016257c6f2400b817e139c135895704da09bc26a8203157201740058344815b26b450080ad13050a960a782a51e420eb4366899114ed1b364aa845f0e1e1d242c084d5107a169406288f913362a721d6c2a51b4e053c2c0893b042a23e2152c14f054a08541d68d9d136d0eb6135821512aa117c09b89a9143a1c3c3aa8760854b053c26e84e70ab60eb415a8d991e463ed415289be8c1b255416984d508ca073c7d043ad816a43dc54885810a9a163c79181d71d82435474289710d9a255c51a860d075902d64d68a0b016a28020a7d0ed0e52053c08c838b84d630da0a7c38b0286053c2a6858f12be135439484e7157e080c1358f2a8717053c2a6845f08c211442c786bd03ae38741a189dd0716003c1b3849905ab255422f870b05aa1c8a394c54d0b26053c39481190a9a117c230858f0d7a075c70e83430d06003c4c4c041035922665428954829f15342c98899029e04d422e414f949a226421a826b029d0eae50689d1075628220a7c9c3152211842328d7514ce041478e8a1914d627fc4c482b513a6053c0a289f093a7274c0d889d494d7255401689a5149f282c1948982949b226409c845c93ff27f40d889fe93b728a40d88a449313255401689a5037226241948a4c937328140878a6c9133226452d49a992aa29ac194898c933726a44e3489988ba04dc394c581086a25543948aa2875b27142c08955005a368c4d2864b141a22641d6460d92aa06e4527860d137104164ed8104822304444cd8a0c9523255417d82fd152127164e28a9694ef25544caca930652265252dc95515320ca44cb489992aa0b4c44c49bf8b02255453b89bf14b627c258bc9fd140a260c6a18a12822304440878a02820b283408289d0943300f401d89d4837306e40d98a188e4b11f43924b13860a3e8a396c8cb0e5a125c3974af18f6243643c34ae789ba1354573854095db017402d8da095cf43f42a24ae199ba112467045398a6614e2485c103021a2f0a3f8c51d121512c611484e309b61b44258853f061e4082352c7f110e117662ec86a486d316746ab414986d2054c0a48b1895a32b445708ba51765125624a8c2495c701bc6934ae1829e05245d04ad198762f540a28c149267152c0d6490991c224cc4844acb8a8e3b742a24a8585e60bf45424aa78a3a10ba51ec1b71479290681689b51009085e19280a5159d084e28c8216841b08346538c9104262cda4fac4db148124ee4aa89c713ea296c54e47f592761fd2541caa7150633f417f8ce8954f0c0417d830319e12a0e17e830519d925b61db83b500e525a67a18d98928b120429047d99aaa1f624a0c11d077d24ee2b287e08bb30e642ec490d8aea38f2459c345087519ae28c81d90cd5106646084191165242e2818544920f3e342cb48ef8aca230a474c4191c29233e49b856511e922d64b6896890eb1b7448d486f822a3b92434c6d30b1d1fc684289268fc723a42b288aa8f4b0a64413408b8596022a3cfc499058106f608381bc839305f40e4479189b2138429f4705849a15442c844758a9e164218fc475063e312a37cc15d180205a45cf46a5913a0e8445a461b8df612b2064c0291cb20322052c325014a2cba1adc61b074241fa06dc0db06b51a8e618893b0401186e6d789268bb3229c1ce889c8a57073c0ca42a190de0e74433415b85423014623815b17750f6e1ed852a892b125460543db92820f6a295c94118bd12d60e881f8896702b40df84b4896312cc258807282f305e486641a5834a311c0d28c0502be2c9a25bc53b0a6a3dfa25ac1f30bb201e223ac31f15d910f61fe86a483bf2dac7aa81de883f2b2c84c43e387c605247f743e3983a054c58b431f863e2ddc5d5815717450f862c4855e87b7319c21e8c5a82bb05740b18bb486d3302c597815f18990d6629a8ae2863f05240a28be285bb02f463c807e85432f7c5d341a5834a306c0a38b44834b05240a98b12831733940a78bfa81ff2a0c07f821511961594715890681ff03fc0c5828906d1062e218818b027e05047838af0831710c4541818b1a12318408781a502662b9c05581710bda1d046308ae701563c1c5fa8cd3054214ac57081f31c1e32ba150cae703d2024403b8e1916bd082e0f08db4834b050c03d83c10421063e5a48be3029a312a0c5c0ff051223e207fca830ef610c40c58c4301fe305c16e813e831703fc09f8431034a10c407f814103162a0c3b08b2904d6063c105879f07b60a444b1893f12620a84422420b87ca0f8c18f832104163bb404b8d610d46434a16ecf07028a2f6a0c5ca83086203fc0c5813f11f2069678381a48317050409f83e507c60d6416e890d03150b766ba8af0831f09ac64685970582063607484b90da103fe07f84311506063447c82dd04d63bc40c7901a85bb232c2b0887e831b03fc1b484311506) (ReplayFast.packedGroup 6 0x12f457384dd09aa43ac2a241118a821c8a05ac0b5034e0bb44af8455086a11842328139063604446b781b9142a277444c814f0d690c6e4af86a0834f02d41768455086a117c23281a713ba22640a7822704461b6c0cb89c508c50bb6005831b05da002c22f8461097a04e438582c0863702d400581a705db2b9c16041a788aa1c8a05aca5b027202d426a84dd0016156c22f846505da34ac87f82510a7e290405a82ed08be1194695855b04a2002c87f8a71017a25541698771086a074c08e8731029e28a426e84d50a7e002c0d389cb04821af44028a1285db02d426a84dd086a002c4aa82d308be11842328edb097a29ec160813705da3acc78e8a3713461e9a176c2c10016118422f84bd12aa0b4c53d809301ba31441768a37146a236c35e8a14816b255418d84f7016a12cc3508a4f096626b424346a19386134a259c00b21f60c340a7846108be137425e8fcf14461b6c54884351d06299c082895505a629ac51081b1130e0ca451d448782222a4421a8e8321e206e450c8a6a816b13dc0d481350636101c21a800b08be1c3c38880b5130628144f58b09140212cc50140b58222139c26a8207016a2a440b885ed0e8226a42439017110a29ac01e8987145a01e44f644878222135426e854309ce081c05a8a9100162554169845f08c211946ba819b090e1f9c3798a6b116a2014360828f0d411c46387845f1386286c4f784d509ba150c05a843508263a0c379ca910016117c08287e714d61a2439b44f786361c4427b84dd09aa1ca227bc4350016153426e845f08c212f47e78a230de60ad42df84f703030abc0c047298a7e1c8e005895505a63ca41c5c38b20591c461b384e709aa081c3aa870f8016137422f84d508c2151425e46f39522002c4aa8975061a053c527895505a626b4510881d13151b3e29f8a408717002c22f8461121e0e2a18dc139026e0c6a1a9c60d04990c6e21a845f08c2119418d8d2b0d9e3acc3798d6f13460d4a379c4351d66117c2328d2b138a2a444b889a308c725540168a1513b6118a367c45f08ca34ac05e8a910016137423080931f9e1b3c25e81a721e227143b789a3142a1ad64aa802d08c726b44d2431b88b606a400584dd08be1354230854506ce0af425e831b1d6606b4786842505650c6e4aa82d309ce13540498095040603740e7800f06360e14786438b8016117c230891086cf002c26e845f09aa11842a284bd08263cb4470435d864e2a62112c36705a906f61ae8aa2837306e40e181b7145d06e653081b51485002e0dc845f08ca06f42ad800b049634ac27387571b6a288a005c2250016004c7ed81b9137a06f411289b50d6908960dc854d037a164400583190eae1c3c112838b0f3508962ad824d0496046c112438b837226f4387854d037a16444af84d51a46002c230846508c61c441db811b08123e3c379838a8e2306e42a681bd0b22002c18c86d10ead1c3e0dc854d037a164400583190eae0eec36844ed92aa0b4c22f84610f621f2a0dec26b09aa348c0de870f09da40dc38844ed801616340de89c3023a06e42a683b1077213b478384d3026606b2387c1bd001616344e1813909a7320434641bd84d606f221ec00f07bb0ad435b41bd89a606e438384d3037226f426a800b1a46074c2c6811d0b0225542a6845f190202f43988a3507ba0c540188783001e28545338723069e1c3c291843d03791c8e22982ce87bb002c0dc81d3137a320405e84d50b1a137429f897113b2285439489ad023a1cc451a8955005a10d41dc83dd001e1c8a346c95508be29c455989971a8628a2269c80309aa002c69181b903a604742698315018211544a08ab90d19134e40181b9137a13540058d230b1a137429f897113b21e14269880b0d1a35f441e480b935a002c2c6895505a629ec016846108c610d41d88f8f146a0f7435e81011cca26c2401c1b90016163426e8f1110060c5422a834e9007002c26e81b90b1a3c444b889bd190202f409b88030e532acc54c87bd1aaa1ca2401c00b0372074c08e854d0772113c276800f03551ef653889cb048228a23d3ca150d7a272a394c95505a6117c2308803101628cc3de46c18ab6117c1258a1b1aea07c436085250fcd1a36204883d0d1a04ea0dcc00b0a9a137426a87a70e5215042c889c3127206e418a8ed3040924e63d3854d0e5216440058955005a1184231843507623e3c44a8a3512e2270450a89ad134a040478389e68f4f1e9c005872909aa13742a081b9062a29640a147a78e52002c2a6859103720c5426a84dd0a82139c22a8ed30f4d234e0f781f3130920f6232846308121bcc09d47a7840e1d56306820483731ca42a68591037209ac4ab41b98826137426a854508be06e4469472992c2002a391c107020226c20dec955005a28944e381bd15511c2e4e182048d7b255401686bc8d9b399416746bd935a041c4d245a5820e04344dd438b829e0d4e4aa8a15153228a44e589f914c606ec1a98f3a840b139c26a820512aa0b4c22f8af0837325544f48a28829f43c44d0400ba1da002c08c838b029e06e40a043ad93fa1e9c87c8786829f002c0a78139023215342c785a5075a11dc06580bb03591696021898889cb09ac3b043ad88ee02ec36f414f8016053c4aa845f09aa0eb42728f210b4a04cc387874911f22652272c00b026a0eb2269cc8112aa))))) (q (q (q (ReplayFast.packedGroup 6 0x15b43f744dd88061b9c646826b123603a42cb86f10866116a26ac6510aea3bf2161c677058507c60f8841b126d134e1e082ce897b034c6c68e1f1c2112de7ce82ce86ef0ddc04d4369856a348213bc12104ed002e0058368809f002c02744b3801614e224bc00b10dd0b7600582dc87c3002c1f04487801612da1acc00b06b111f60058c7888cb002c5294463801636fa230c00b1dc90c4e005831280ff002c03f445f8016275a20ac00b0a11104e005904c87c7002c83a43cd80162c721c4c00b07110ef60058f7e875b002c76543ab80163d1a122c00b04890e560058f668717002c78a436d80163b8a1b3c00b1dcd021e0058086819f002c067435d801635921a9c00b0abd0d26279895a834b099c134868282b7069407a815a866b0f34328860b116e20cc35888de8637158445342ff94960684249898f04ad0bb62b687e085ab068428f42d38ada15ac3f042c3856a165a112c4db09c614fa10ec01d15c9081e07781a1179508161568d5a83e305e44a841bd87821ada0dccfbb044607844b482c0835b15b43fc41a9883a00b20d3c41d0d1d060620588651cc620ca0bcc8971cc621420b1c3c10d661ada0b0cd371b65057e69b8d4e81930c7c06486f916ee2e8a0aec1570df105260a4815d02c6055c0b58b0c82bb05241f18c0902be2caa0a4c14902ba0584600415d82960554587414987c6312a088c29b0291041621a892881bb410c7e140c982960572052c08f014902d61da8888815b10541de40718ac221aa01bc1f702f100b66c58d92801701c4005895505a6117c2308465015a02d402d8045008e2bb40168a0f1366284c3978733140e065c75583fd0e9d00b605a8037005a002c23080ad08be1cb41fc8110805b02d4056800b020a00b41b28cb0806f002c05a8aed008601044f2814d135500b60058aed008e22540218a67008a00dc0388955005a278451f8a87155204040db82c308fa18cc2e740b580e21e6c056c0ad01920374229818112aa0cb44cb80c9015a002c57684d509ba015c023805d069202d42a041818ab215341ca800b15da011c022804300e211845548a3f150e0db4392411180260044005845f0e021c6424b8712820b213c0058aed008e0114021807108c22aa451f8a870f821c92064c0ad12aa010c0208111064e269c50540ad8192041405681110302135426e854100f20c54368811b0efe43c40d34181862a25541968a59132d0326064810582220d744aa40ad80e210d44aa802d09ba1354230846508ae11744ee88990302259c1a081a9084a06b47838a67020a3ccc0568541206635bc79681b91b46192c35a83aa835b01c422e818112ce137437080ad1e2106a6038845d0e92115c4ee854d0ab206a44488432835301c422e874908ae27742a6855908660e4409f891f028506064aa8111037a002c1c5411180e22aaa056c00b05d901c60058071015a42bc03880dd909e002c5768047008a010c2308aa313ce25644a48a8c816b011422f84651a5613b2056c071008e010c005854d0ab202b41ca90ab044902b6005807115da011c021805d08be113c22889cf109e02b416a880d13c61a2439f40ad909e002c57680470086117c23087270e721d2c36c880c80e315fc2ad855900e21534056813501b902b608880b500e202b40c081a9030225540168a1513962acc4cb89ad020e0bfc26989bd144608e40f48a5d0f5a25c452241a98efe134a0d3c955005a28545598a45149226b42d282ff0be61eb20c0c00b21fe257c4db814f919615944504111815a02d4038814f0b4e04420a7c45f08ca34ac0a7845f08ca34ac0d3414f8ab6094400590ff12be26dc3de89788223156c2ac80710a9a04dc06ec335016a1022056c071016a137426a80ad019215040d38111186202fc1a687228193002c22f846105da12f2056c4dd09aa15140058849155e2a642208a1480e301c406e8181015a04e409a895f09a626f47788e030dbd02b60c080710efe437c06e895f016a02b44af877f136a437c4ee8895029e002c26e8137019201ec4028f11035a2be206ec4d51a4606a403880b50302037409c813503e226f45118ef10442027c36f41f1816a01c40d4818101ba04e40f884d281bb07c43bf90df01b9080e00c8af8819329bc5098a61144e27244fb89ad0b4a06ec06441f1801613742ad845f08c243fc25e8f231f9e07c4511813904961d844d441f18016156c3bf824d136a25e20c0c071056a29e42a684dd0b7e06020d3cab300162554169855b08be11843d882510f7a200206ec00b09ba135436740ad943a1a3203cc0c1062a1bd2038c0dd016a002c4aa82d309ce13542328139040e01e4408807106323e841024079858202d406e8139026a069c18d89dd113202b427384d5040e2554016845f138628d41018a1b13de07c446983530a4608743038605021e1d044f9807913250d4e05a834486370d9c26a84e7040e117c4e18a1b1352234c26a84dd0a863c8c20987a285db43f4875420389ce1354101895505a6117c1d6419b82120322088c55b08be11941a9819a81bb0b041768111016a002c18d860d1862024c09b891901b90c6e26a84e704061a3409b807b12650bb6088800b08be118418c8f41058106b600c81ad1e7203ca088c4dd09aa044426a80b50016137422f8461097a1514860831715bd069e005846108be) (q (ReplayFast.packedGroup 6 0x2faa0c1c53f0aea096c15a82230452089c238830b0306146e7478c870b22046c39d430b8da6018428486d48307088c12d853f08e237ec15882b50616217c6a582270452060c29f82b505ab15d42c9420787820b520c1c21512da39940c187c90f8a1d643e181a10a2e0764056864509b9060e103851b0526223c43e81a1030603bc5e2451b8ae61dd2103cbc70a36060c10387768a37207c43b80ef17950c2e11382290a3a12ac620851b1ee612b4185896d1979152603084568a8730cc64f814b02aa303c0d68b348a8300d443042a38342303a0e3c1c7054514fe15888630aca215a29ccb8f07b6053a101ce830b9a363410180f289ff0ac4432447f878204fa16ac0fb0407080c09d425b8562010c02080451fc6096c42f82d50d91096e15a82b1053613fc3658fe308fe096c3a685650e29096e0ee81a10a2e13742ff85fd0c16349412d8d7b008a010429c447f9fc60114020821508fe1d3c0d0851703ba13742ff85fd0c16349412d8d7b0a7339e40ac8b1a88ff0a442ba81dd0a72068428b84dd0bfe19842de847e8a7315d47f1801700b61afc3568e8f100e16445a090c289ff010c02082c688c3300c23044e789ce2de4149828f0ef1139e44187a1051a1fda26ec2bb05820a6c6e7445b8086377a20cce1f0b290ece1b680fa875f351c7558786863f3a0c6a7431b828204fc03d8e8301d909d60ee81a104e90bfe0778bf3078203d462f8c25028e2d72164c33b11810a8e0e28b64831b0ebc1d986d0810b07c40c683b3075e1154368854913ea41141608ebf03ae08b47408073010a38c20f8c18d089e05ec6b98e6506ed06b670782c082f707c401683b1035a03641dd83b9089e05ec73280350b420a8c2b584e68557054423c42a384d608b448d8f75049604d40e683cf035505ee0f8802d0762100c0d683970b4205ec2b582a30a7223b20bdc5130ad605ea151c5130cd906b620181f1005a113c06c8f0b07620e5c41781ad11e62494841866c835b06b449a894f1c26399a0d6c1ad125a10640dc41ad8a3219b20d3c78f10ea1f820bdc8371a2a20d206cc1f1005a0ec406c80350ad6229206cc40303e200b41dd83b90762113c1f582ab054603640d6856b02f6106c47b40d99cca0fac167809b023e04d404181a701b234cc16942a383e23a6c0f882a3105e00b41d88e650806113c20c82b3187a2f8c0778cc510f20a3c3f942ab8dba4112105cce5189a05445f2415d85922cea064c31f02ba03220f8c06107760ee422a86d112c215220c0c56512a101860c68163005a003c7028403080e0fac747818100c207c20c0c181120507c6016800f08b6058c747818d1c0a100c20383eb041626740f888c4841738142a885b91f86064642c82bc80c311442d48551068206941608061049906360c6856b06350636016818d02c505e609a8d4e82c700b4007819104163814201840707d6058c2288f13118a0d2c0bc856505fd058e7028403080e058c22d418185fe249a0b1c8c507d6060415881631d59082e0c8802d001e100c20383eb1f6229d40c088c483230194016800f08e21f92007c407001e23ac0078407032222a20dcc519055506462038403001e40a4462418d89ba063422d400f801e13b2038c341034a396c160806181d21b42007c061005a06e427f822304163eec03882c1026e01ec04a819114fe2b8c0078d4e89ff100c2b5889f0ac21e5427f841d1c8a1464268c1d909a106e6030856b10ae1e9445341ad8ad624120bdc8731f9221cc342879880c300b420183d108b605ec030818d086629a42bc81b9053614fc249889f081606b428c85410d2a16d22a0c6630ade210452589428a7f4224374418d84d6323448d818d0dd105ee7b984ab0aee05ec2a343d18d020d0c1a082c30f3d01862b5840b005a100c1f5843314d23a442bc81b9053601820dcc2bd057605ee113822904de1cec434406180c2228c6ee86910d1637fa038c20b026e06e2016c02d00e205ea1cdc8ef113d0cd62b5889e805b00b4038838f080e0fac19a434b883622da0f8c8cf08361ea432b8db10ca2190c0f8839b1a5a208a19ac335106622dc1a58864866b0ac47568db91b06047c205833485ff20ec47a841b01de37fc328860b0c86399c17f8871053e160c12c438f884a15f4720845b1c4a0d561aa83091ef636ec1c740718ad601c418d434b8836398a17fc2b11d5a0af47378e0f0d6d01c6038802c85db106c44e40719d1e15ac2b687d2805b101c201802d00e223120bdc40708062312038c02d08062304038802d080605ec2b5883705da0ab41028e930d2a1a4c47e86630c160bfa038c02d0806231a016c40707d601c429f802d063a15041a58893105e39fc1e8434b863a0d2c2a0c8711076048482b402d883a00b229fc071080e13b4495889b0242215481e83d089db15ac45544dd84d6323448d859701d21bc2016c02d1d3901c620383eb09ba13b429f8541069601c447045419cda10740168071124d14fe29f841d0f52150432a882f0d2e1faa2a0c7a90caa1a5c6c9453f883a420c2d6853f1b16248a29fc31d005a0abc68d8d951cee1e5a29cd08b11ea00b447944ed880e13b445544dd89ba40a429c42ab8556385229cc4dd083a101c452802d115113b62b588ea89bb101c26e84e70ae613b2284c907058113de15487be89db15ac40a44e79256) (ReplayFast.packedGroup 6 0xac412d8031061605e415a84a91ede03f40af855507cd03f61478f6f078203f4747859709ba35b4111852881fb03647b780db07820a3c2ba859b212a16042c883ad06a60c646b683bf160203f40b0851f15fa06d458a84470b3105860e3873c81b33dbc70584e109a60f92018c57501b2108c2a48459077600c2036c00d042a15d40bc830b04b60ad4158829b00da05840908d2d0c3a188432a8203034e036469b817f04be227417680ef1df9097e1fa8feb08160e72101c643119a0b541cb83b11cce22da0bfc3b102fd058615882b504b605e4185800d00da08540b088c502f6069e2b588a082c30ac415a825b02f20c2c006806d02c2069c01a820307760ee436888c0840710ac7d8893c834f096c0bc830b001a0ac415a806d001a0b0c45d416182c222ec0bfc42508ad05861d888ba80db05840368215118901b603681610aea166c2b588ff0ada164c01a83b5076e16441aa8d59034e0a441634161842a10440ee817f0cf901b610a8fb1081601b40b0817f87e20fb445441619a5a188432a8d1c80db08541118229044e060c2738fb1086a086434e842b117e25b47b9400d82fe169c03682ff02fe41f41b782b502f2053c185834508760dd41b682c904be1fd4755800d040604d40b0425f84be230a1b7c2ff00da05fc83e81790616053c1b7811f0cce188432a88bd07350dbe1b784019d06057a1b7c2ff00da05fc83e8e5302f215f4831814f1a8e0ad4006813b160a0dbc2a5815e86df16a427d81210fea0b245ba417f82fe133c473436d9a5a188432a88bc801b351c755800c8697380c6a7406d85fe05fc15a834b06da0dbc0a7806d1ae623c46db850d04550dbe1b68e651a6e0b3c1b6839705fe05fc0bc830b0536102c46780ef06de1904462812108950db617f836d0856096c030845d02fe100423f88e6891309642c1836e88ff05fc17f836d0856096c030845d099e10064788e51071334fc792436d856a05fc17f834b04b615240a7434b886a10ac69b836d118a239c366834b086a0f6c6b68d1686db10d41c983db0b4e0d1217fc36d0712109c0a782ff072640bc20288b285ff0c2c0bf836d0712109c0a78393119e0d6c17f43c59cca34f4808438986da34dc1c4817f068a0f147b79011080a21fc29f83da878b0b3c732847f07b6101443f438984520ddc80982231d06081a1b6c17f04b60ad421184010a920db44718229044e0e2408d84030e410e26211868321010db612d84230a92148c824803482ff0db40bf83891ede00d41e2842308ad0f160bf836d07123dbc03280dd1a6e148c167851b029d0e2615a836d00ca34dc0bf85230712037416783d902bd0e261a8842707120b3c24483c48953401c254842719ad14a63ec8b0082ff05fc032447f9d063dbc23f44dd8b420a3c3ad417f856a0db469b859b02fe16ec28e85b7059e0d541e2c0dd1de203cc824853882ff0ad412d836d1a6e071c18581791ff603740bf8223059e108c0a7839309520a443c68bf30a3e095484a417f9ff6071c470856502fe34fc2e683c5084607c482743c591c215941e289090f260a44566417f9ff6071c0bf8735121223cc1c982fe86db0db41cd44a9988a3f14254439d8a923994108436d86da0e740a7822302f204847028d3709520a442b08788895330641e082c6873b05e4185829b024208646bd861f0c0219a41ce905f11c10e7627985151b1214a40cf81a109263194451856511b90db60bc841107e2398c185c30b06ce1584418435586da35e2185c36704b60ad41588355061620bc41584dd01b20b0e161845c8617088c114822703060c2c2b687b886ab15d41aa82b5086a0e74254882f085616a2254c57509510e762ba836702f2096c15a8d370b2615041db83b50dba0e745a18c450a9b051c60c45419a6e0ad42ba836702f2096c2c983b7076a34f436e82c7073b0a443b54355856a0e741aa85751f6220bc69b8593006a4044284c4bd059d0d561ce836704b60d5428490132092053a284c82b0a9207c401a8459105e03041a082230da2046c3704355886a0e747208d370a1215041ed854d0afa404c5c783548a9b03741674541886a0e4c69b839d0a81142628483668a83404429fcd3d059d0e761b382b50b72108c213839d105e00d42c9814f0a12146e69b842701ba109c01a84231a9e0f64459439d86ce096c15a82230452089c1ce81830a1315b43da439d884620ac0bc83671a6e088c213883110521dac1ce829119a2399416344ff89ba108c2a443679066351c416856f104d05e61588179102d060e23885750a3505e612d82b5056214fc10a818302f20d9c27f854101b2142426e88608a13142422e45419a7e34dc1a7877310b61504149875a8a8337ac6668c450882335c2a582c689ff14fc10a84fe89bb0ec401a436782f2060c29f825b056a0ac414d821f044215d41b3896d0b250d9e2ba8367095300d42c9436790f21f342c880ef0926183c42f84a9156905e60c1853f042a15d412d82b505623a3c2c8831903aa05e4110887512da046c01a82531126064c2b4888a82f314fc7478183056205e4748854082f314fc15a85750b223a3c18c81830b9a35640ea822b1f1a124c2cd8367038e0ac40bc800d0952217c52586650b96068426e41799d1e085431b81790a99137628b84dd03b21dca2a6cf6f19ce23e465d8c9b04aa))) (q (ReplayFast.packedGroup 6 0x222152c0110d710a8e00886c28543004423b428980221d1213ec0110e7509de008847084bf004425f425b80221c5a121c0110dfd08fe0088682840f004414441e380221bc20e8c01103c506de00886e28367004436e41b180221b520d7c0110da5056600886d0820700446b1402580220092039c01100e5011600884988087054459040138a260b32008c0130e0635140084041801a3e0a00ac10304bd004615280110082010c00a844d059e43a46a740159a8a1c0c009c56b0dd9004602280411fc6004437b81b10d9600540d08167193d00460d78fe3008a004c00880410dee00540d881590d9603bc3778b63054506c63658fe30dee011402181a1179906be7f186f705621b2c0d78045193106be15486ca833b0fdc13b4187801a1512085c1410916050a083d00719ad04060ec8d7e80bf017c15040fd82160d4a070c40f079502be08680b10991029609088bd0c4609f202dcc391826052c661405995c2313202bcc4d1646307a023c35506fe399200bc45d08b20d747af401596862cbc0238b51008a2cd400a805b015e015c5988195176e016455d903715e6050c00b8b4d01c206dc0d98b67018a0ca45ac80a51ada11545ae40e1808e2d445a682f300862c2c0838b3d0a620ca45ac825b0df9017609a8b6080b302bc02b8b3100b600540ca8045166a010c58581fb018a06cc058805901fa2bca02cc0431616011c5a88017169a0bcc4b58d4f06c604dc5b04017802e017416c405780862c2c080804716a2011459a805900b600ac0d88057169a03840c38af31202081c0f485e5153e19ec5ac418780862c2c07ec133033903860228b35015e010c5858abb03ea240481b8af280af011459a81b10056010c5858101008e2d441c182f300ae2aec19281f50ba22404196874115e62d8478c81351631015e02b80fd15e5015e0228b3500862c2c02c805700b601740c340af808a2cd40218b0b00b2015c02d805d035e2bcc0578325016203140708b31030f24040f48ab881c3004446c40af8472010c58581af15e603842f286310bba17840148101020e2cf40238b51008a2cd402c8057002e016c02e8383147a2d9c0c38b31048607442e88ecd169a02bc2338ea305ae096c5ac8ab906522aea057c045166a06cc0628107167a011c5a8801500b6065c69581e9157602bc0528fa90b1a2d720e8c04716a2005c1798ecd1699061e11c8043161606bc57980e10bca17dc0148101008e2d440228b3500b2016c1c181b102ea1d4c0c3867b1b462aec2338b5905e63e2c5a641af8472010c5858101020e2cf40238b51008a2cd400b805d04922cc40d780fd157607d42a982f305b22d320d7c32501fb04cc07e419d828a2c62083c045008600c436540a5835e02940d98b3d018a0c5c060843c814b0bdc5978107014a009c1c181b50ba217cc0ce8361169a3ad4598823f05c2119c77f419d870602945978107004e174431787411b4617947ca85d514222cc4002823903a202440f4864f033a2d3423382d684bf06d412a85e884b70d841b18b5d16c204742c684551f5d081e12080e0818b031461a40e389021e72062c0c515fe38645d740c5818a32cc0aa814b166e304406bc0d31c3e06b2062c0c51c3e0b0206aca110742354a065c451061e3e12062c0d31822051c59b80cb170a035c06a80c5003200841038cad14ae02740358067017632ac224830101f20d941c380e320e62cec16d42078a96045c659814b1b1a3042101c20311f60ffc4a3420387ee2452057c0af16da02bc57741c7847a06d45084183960211247fe4179889e01820afc53d08b903b631f80ed1c0a0ec40af800f08b9057e07683b107a1045608a83e281db12e425d8a69076210a40218041002e004402b805908b61a6c191815f08a2013c282817901da0fdc1ff870c81db03b4285828116fd057e1d8845d07d63814534869b08b6102c0af84ab03060a6c0e38dff0caa1a5c6ee87150ade1cca0e3c72b0ade1c320c1c3b108ba29a434d80430af2011c1c8855d00b2015c00a8041097212ec3e8813516fe101c7278179213e09443f241798e8615bc38e415f8e3e15bc3a340fd8086353a06cc35f074d01b6212854880632cd412a8b0a801b003410a825b00da00c406c892109fe238a06cc031001a01b469b8215061605e415a8219053603647208e0b09c2144407e83c50996199c46f861f0342424207ec5971efa124c6b683e907b6047c3b1895c81b300342ba806d0b36109c230806d084e00c40068215061605e40af811f0cce187445488cd116e190c0564031801a15d40368d370b3603641018e8f06aa097c00682031d1e01b406c80fd0562096c0188d37056a40440e385bb0305080e006806d1a6e081c101425f87b20b3a103d011084e1422101c00d01b201b407e859b040616ec1ec815f1d06081c23e813a84070ac412d800d006234dc1858179056a39047d88d4b068a071c1e08671051e1f6424e8c931649071e0d5855507d103f627083d71c150366158825b001a01b40188d3701b203f41ef831b02ff0ff41ff88a081fb00340368d3701b216ec7b782b104b600c40bc82b50b3603f40bf83c501da2cfc0c184dd024a11f47ee41838c6e1a9c2ba859b0b220c641df811b04a6104c0c185cc82ff3dbc74785971efa35b41f3843b07822cfc0b0c28f0fad03f6006806d1a6e) (q (ReplayFast.packedGroup 6 0xa9404b86b7044608a46cf8459001a10cc7f982b2812f046c0ac818d1e0e089c1528229063208941118141012e00640758e8105b60aec17682b285b70ad43e842cd801a1972163c00f057d0a86016845c851f39c414a428d84be0d0c1a0804484f30fac00782c104eb03b4137826d04ea08fc7af825e84ef383c0a0427584de08fc17f425f80c21172101c455005906fe2488f5d091906765c7843a82bf105c6a040f7801e246a070c1bf04ee085407088d10ad2237a070c19d01c203dc8098277042a080c0af88b70ad222c2101c277001e20b42b8891b0f6903860ce8a75001e085448d82c101c21d6c147828d0f15077e1ab82d0837f03dc80985750b52108c28e800f09563f94372854706120ba41a38023122d067653a827710ba29d42b7885681ef003c07b82c0821f15b43e340f784d629d410a80f710ca09dc2b587fe81ef003c10a80f712360b04136826f01c2043c0ce823f08120c6c55f8c370285067607b821514ea003c48d82c101c2139c090826f0aea16a421485470b1a09f40ce876102f211720cec43b092a04dc1d68c72821f003c16080e114ea08541f5810f0a8e163422e843b09c9043e0078215058209bc136823f11f10386137851d001e038207bc0f7021e0dfc08783f701ed043e07b85750b52102c635829b04ee0854087820307e60c7413c84f910761334833410f84ee08544a3856f113d03de10a80f7118a15d42d4840b0242352468c40f78aea16a42058c6b0536067419a40e192fa410408780bf0541003e007800d18d502c6063887a801f02c40708229044e03dc0078215081206fc15981b1825606c20dfc0f7057506c6218825e835b11441ce41638b3a0d52052c29f0149057e1548274821f09ac087408789d2021a096c51d1e21043e11181de806300c459e40b18452089c07b800f01c2043c058810b025a04fc21883c106ed052e09182b2825b08a41118ae91fb502c607b82bb0452089c087800f01c210a41118215025a3c1c08d8ac102b20b6c058855708ea118c11287911de63e940a081ad056610c42e488f9042104b664384af0e09043e07b8229044e003c07080fe801f06bc007815f0b2d03de113822904d6043c07b81af02c606c207bc22904de0ad40708223025a052c6cf80971d66006407b87d0825b09bc135842901d60e5400c809d0259052e114826f01c20854083813b1d4a0dda087c26f04d60ad40708429044e088c10a823f054a14ec29a80ff077a1194087812d020e04ec6c6804b0ea222bc157818e825b03fc09a899e821f1024096812b20e1038611382290af20b34070826f0585041e09d8d9d028503861148227059a15e42c940d9825610ba06bcd3101c1032e69b87d08163078c152859680ab2f240fa8ac4809702c402580548163012c5ee8c19028a3112057c3ad0261015670c82c6809731140258cd7200e052c06b8c188097012c1e0804b1e0e311460c814720322d0a025cc4501620d941bd8385070e3344665810f007e0bdc7418b8d0052041c1dd8adb00aa036466a80af009631da057ccb9171a00a401f8cd1188a40142c9814f005a11442918ccd067e1a1c1898c8280ab334417b803f188a043c21a8deb00aa3114668844519aa37ac65c8b8d021e031405781bf16aa032c7ce85e5200a3aec60c405599722e340148cd11ada030466c9015038601541d48659200a3fe481c84670a4612921ddc1071d060dec6688385199631141c380b10776111403d8cd5168604dc2a643bb971a334417b8c45021e0d9406c8cd50b2605e40a74107820e388460c4107a0f63a0c23440b18156029c83c8ada815f2d0c6228cb9018a051c1638107183202bc1078c96815f034c3238cd1188a031403b808f004e06fc0588d8d152a332c35780af0bb610d46f5809103d21aec5c7905b1ac10ede0168456862732e453981b5037e070c64b8ca5062633621dac2671c02092a057c03f05ee02ba1d3c1c1016225aa06cc64901b10e8618a8ec6873b121c1a2439185520abc423436f8d2a364a1aac35106de3c22199cac515760534567432f835e00b40d841eb8836424a070cd451d5608540e58355029e0cbc278839d113e144c1c8833b063a0384337863b0cd20ccc69a8efb03d6126c3ca432f873a227c1aa8d451d5608540e5814f0a260e4419d831d01c20cbc3348da90f0d0e7610a839d0aca0e821aac5a706a90e861d0821511850e860e582af15ed0d561aa81cb205223021cecd4521710d560e5889f073a22841aa88f109de3edc7cf882f210613446a0439d8396227c75585a70f26140418e840f0cd5049e0f38127050d0e6e80d83ad027d0e461f783f311410dfe1ff889e83a3007400c809303a10dbe20a839086db3a0c09d40cf819e0eb409d436386761ea431c864d0cb622321aac2151b6e053a192cf11062e3f3a02fc43500bd0c8e32b8db11a590c2e06780ea85ff151c22e8229044e06ba176c2c1001a0aea043c4e309b602ec04342db845209f207ec0cf1fe9004600880fc82f300440bc42d780221522036c01100d902160088084801f004400741a5802206920c6c0110319058e008816280c30044030402d802200b2038c01100e107c600881f082f700440bd4079802201e216ac01109610b36008896c8593004481942c380222a2a07fc01101fd00ce00880328517004414540898022) (ReplayFast.packedGroup 6 0x91c21a838100b6152c1ba8cbf088a33040d68b3d028e43a4609405b9872330c02d8155057d091e15a824707032f4c61c9095028a383c6094247856a012c61c80ab048e05c42f6874108ca07d463e81cd03d2003474182b31cb63eac71c801b003e365c59e838102aa330a1c0c0fb14ca0cf61c0838706a5091e1238e830679119675c8091182601dc15fce0f167906c60e681b0837b13ac27184db05b906460de8465057e06420dec4651a6e06f2226c44d165d11960c88e832002074c25e81b7027d0afe78682be88c715c441644619d062dea22dcc3918be185c63443fb96e22fdc5e983fb0bcd0d6e1ad814e851b1634146406180c21c1a22ac4bd2021082e6b58ee10565062e0c5820a88a306dc085404188560104217444d96ba11245ac43b1836a421a1c7c3b1071d110669b807b04010e9620886ea85df04ac0bc842e85bf01ec13b412382462672168c4171299079600681d28303060444f41d38b82074c07a8e1915d5074e2e081bc805b00b40e841238562048a04dc4b7013506f60de8056824711342a88d210aa20e94220857b0aea15f42a784db09c613ac0f381e50b860aec15e8179024600940e980171a7e1e1469d82ef208e11cc16f82d083a7074c82a444d8aa20a12220c57d0aa20ac4142812b08563a621f8c12b036d0e961588e4e84f7003c7aa416787e209ea05fc0bf062a0112029c053047a179c1d28a388087059c02142c98592088c37041878a3a061a152c11b0549105618c811d00e502362ce841481130224046443f81121df2083c089020d06060448180887b0224352442581122322207c089212d102604488ce86b702241ad440781121b1a202c08912390fd60448ac287e702246ce43ef81121d6a1f6c08920b10fae04488f887cf02246ed43e581121aa21efc0890d890f46044884a8797022441143c58112210a1ddc089107d0ed60448864875f022445b43ad81121f721d5c08911cd0e760448896872b022449f438d811221f21bfc0890f9d0de6044888286e7022449743718112252a1b6c08912550da6044884486c702243fe43578112258a1aac08910a90d1e044888686870224498433f81122142192c08911990c7e04488de861702244bd42ff8112238a16ac08911d50b0e04487b28573022446242a38112254a144c08910290a0e04487f684d302243b3426781121e2a128c08911ad093e04487ec849b02244384225811222a210ac59d0615084e05d8783058507860a4807b06da032207fc07b1a6e2daa06dc1410286036c07f41d19c0611720dbc0890811064e6bb8212807f00fc01d8370825b1b5c3bd411199c2339421f8c4c819f038428e8fcf025a0c944038267022202543398193019e15ec26140cf8b3616a40db842b019e0a8c1ab83aa836f141c0e88e470a3a166c80981b71e360f34351813a839f32fc660835f171104f67528f070279072e227802c836307ec52840d18842100c06881b10806034421084b72101062e0e5818b18cd072e0b48157178506c669e82d681af035c224844116b5069608d81b2832f184c13240f783f607341ac8a5081cf15dc2474005800a3af206bcb57087e2d4a052c0e70275022606b8089014a15943d28856814b169c05240b5917a04846a840a581ee35146a38215029e3aac0e58089016a20bc052888b0ade21b2052c565014a1e4a05acd2309de08546a280f7029e3aac044833b0096065c05a849b0aca22f409086530cae19a42978db10a4e1db42668ea6816b351c05a83ae832f08546a280f7029e351c0e5885708220d8a07fc0cd048903de6948089080a159444f40b5814a20b2044c2151a8e229c2b788d4810f02d40224071806a0b5a00bc01701ee01c412f808900e2005c01b89f5045a366407b825f0b4e053c6ce83da802f00dc45c80f7045a01c44fa8d990a8e167c043824d023a3ebc00b824f1c3238c4039408782363ebc08d813507860d7422c4037810e03a40cb8087045a092c11480f700e200dc6cc8e0d002203fa0cbc22901ee021c038822d05920da415a82251cf60c6407fc13508ba022621d814e810f08b4126825106d209a401bc2d5006d01c603880ff010e02240d8411184d2099c03940ff80e2021c04485a7039e102407f4089810e08b4158899d05063c4c73d82bb05723c5c2a784eb04d206940398965011210aa043c0870afa2672043c087045a3664088834301760a246c68197085e0b3a0cbc22d010e38ea088c22d076a0a2411680871b3236340e7823f00e60c2406c838c810f0a2411684eb03ce07840f281b7010e030408882d500e6065c4b2824b04a2009415a80cd1cf5021e0f082ff0502021c0f38f9106270c7c09d42ff851239ec6c680871d9e08fc09585a711f21024285428984d203a472d41cf845a0bfc699822d05fe093408e8251039e0a2217fc11b01ee0a2411683b48223074c55e40578222015a176c28d0b2d05760ae82de85d33ed457142db9d06050a0efc119186d04a670785a2812f0fdc1bf408d8d4a1b1a008c11b044e0a940468097001e0e4c0ac83190f2201041c9814f0872046c1bc8373085e375c2ce8f770252004461b408d8b4e046c0ac800f012e0e4c18c8311044e0a941148731027210241a8859d026a08943c8808d03be0fa41bc801108bd025e0c68f07012e04d422781aa812f063478382270236)))) (q (q (ReplayFast.packedGroup 6 0x16c02681b5038a30ca026cacf004e085c0268c5b0076000402d804b01622dec0278c6900a20bd417d8c5718a60b147664051804e186411c83290436314a027cc5b159e085c013800100b60ad4249830304c6186470b8239065200447d58c531a7e008c16c404d807600040e6805b00960ad40608f8d045631a40e180b116f6004462f8e17060a098a024c2f106020c0c17d807317e6161c5f3811b08de12d2015c02b0002016c15a81b100f6012402681c50062013c45680f6809f029c0a6838312162f345f881b5009e111c1048bf6809f2fc471784670a4605c45dc85ef17ce18d42378bfd060612841838972809b01ec00081b10056016c02580491a9e04dc03e81331f222c547178d4d02522a84580851f088e08f41d84049a19a006c46c402b80020ad45e1801900f608c400081b100b6012c15a8b7b160a031c43d81c3036a31a461984a71a9900664408afc8003016c025800d056a018c00c8c2f047606ec02a804d00a20004567806f16f600ac03a8bc3018e3b7c57e8d6b00362be2015c019056a003402d806300aa01340288001159e02f4024804b185e08ec0158a1718be116c18082f718b6315c79e81bd009e35a203ac05b00320ad4037800d00c60154026805100022b3c05e82f1142e045c69e807301f6075462d830318d101be0378019056a003402d806300aa01340288001159e04cc03d8d4e80df006415a800d00b6018c02a804d00a2000456780bd00920bc40258c2f047600ac783811300e60754634845b05f20df462b4001985e06ec025823b03ea0004309826104ca16041c082990f55015600c82b500aa092c129822f095a01bc7418afc80df006415a8055049608bc2568c33007a094c02d8c2f0376012c11d802b00c61dac07481f5159e02f403781d503c601cc62d8eb306322cbc62f80a9150101be00c804b056a018c125822d04a630bc3b5822f095a30cc779805b037608ec006829b18d238fc03782611d06242a037c1750c22184c2fc85f303460f1c28b8821067e076c429405580b6006415a8055070209cc0d6405580b6006461781bb009608ec015800d03ea2b3c02a83df00f62cbc1598273052e189c04c85d3021201ba02ac0550096006461781f5159e01ec04c8b2e80ab00341598019185e012c0fa8acf00b606ec03d838300aa081c0258c2f047606ec0fa8acf00aa318c1fb87d480df11844854055826e04e4605819b16f5006602d804b01ca08ec031818900aa00640d68273021a0a6c006811f025601bc1348769052a1d7c3128eb71ea101be0728055003206b4139805b009608ec09581bb021a003414d821903da01bc14b82890506189c20e86150bea3604132856305c101be072804b03ea0064037805b047601540c481bb00c61584006814b1c1e016c086804b056a1f6c132800f0c2618542e685e10bde03cc0b88aa1066629f409b83fa80330034105801880df016c02580e5047601540c4810d00c60ad4741806f0032383c0998135066604a40fa8269048e0ff40b8406f9d06016c025823b001a35ac10582b302e6383c0998273066607d414a89130309015615a824b045a06b200cc00d056a0acc34f8055062600640318af88033016c072800d056609cc0c48075033a006405e806e8033016c0728189001a0acc1398075033a079c6cc8551003201546a7859f0312016c02580e50476018c741817d01e635e45b98c03092a28e42b287da80df016c0728189001a0acc1398075033a02040f3801900aa0e0c2cf80631a9e05f40798d7900de17342598f6d1f5a2a0c40e814708990676025813b057e3a0c0fa824080ab003415982730312016c02580e5017201ec04e8075057e07d4563813b028a3a0c02a41899a6e085c0318b15014e26bc00682b302fa2afc6a7417d9e7a3a0c07d82811b1a0e2c2e640fb827e0d641018d3f1da500062f98741047607d4000809081cb018c00682b3031234dc598819d002e003c07280fb18de00f402d810d00963a0c5c0823d0fb605f469e8c890aca014c0e3417d82fa2cc20c4c5cd03122cc405c8e0f013a303400c814501e62f220c4c14d179236340bec147181903ee6b581ad1dc2383c598817d003e28ac0a681551792322c19e80fa81cb029c1ba807b1661018e02d804b001a0ad40f4821f044606b4139844107060e041c3810d014e06240318d6b0416007c2328b81047a0a3c41c80c70c4e18a43128bc90bc617742f68d7901e603940e78171191201bc1fc8137086a112427e40638096018c11e8b8108cb3a0c0cec14d1791018e6378063014e043413981e900960a5431386290c4a18542ee85ed04c2073c0a3817104aa303421a8bc91b1a34f409b819c8313012c015823b03760a5431386150bea174c132818503123a1c1788581093e05cc23384c7095a32821c3c04b166208ec14a86270bea06147438173095a2cd21c0c04b185e08ec14a86270bea06147438173095a30ca1bacc2f01562b4a15fc23b052a189c31485f50bba3a1c0488ad4848f012c11d85ed0e8217cc0c280011d0e05cc04884ad15a909065628145158d061611d81bb0309073e598880f15a506b600682b280b70ad40d68ad918720e0402d807b167a051c6098f3f056a32fc61c81ad15b2012c707807d167a04dc0538cc1088a04cc5c481cf1472090446c8c7c835b0ad45328c39001a) (q (ReplayFast.packedGroup 6 0x442001c22700060024003400380020aec00285ab001e089c12f8019031a09c401b8015010a209428c8002802b088c00a87068033100c00c4005801e001420582cd0fc500360f8843e800f003411f4005800a009c007814f00023e0c014802b0062001c0048791007a0fc41f98e0f104a34f40c7403d86a200041f4803b86f6032a018c031001e053c014802b00020aec7c18223044e08a402c83db07b2209473d812f15c62be408181068063003c0a78029005616740008f8306b200c4083811105162092018c135080100ae2ce80011f060fd411187070022121c741850a8053000415d8f83001e053c0db801100f210bc21b401184461c1c21d80111d6609da013c001000a3e0c1118227031a00340ac823f05ca1174201808506da0b0c151830b063a140408087a88033088c383845d002b0b7c00840058096088c0078001002a053c1c980190b360b340918027005210ec29e870706b23c1c002402987e6056a002c2cd020e000415d82270452040c00282491eda003c0a78223087605041878e0f083e2b22013c14f0f1a0d6c148805e80330054007814f020a0e4c11480010862027c0888b5b02a6317200ac00f0002074c15d80150866412c0f882d4802b000415d82230452100c04f82c90e0e0d04008825e801b000415d822302320182005c0010575002600080790575001e11382290002105415d40058a3a0ba415d4003881210944748088800334dc00080051102016c02583830012005402380050002003415a80031d060acc72d80071dc21fa409d4007800a3a0c003800d056604ac16b84c518cd000e025805b000222041c18009056a0434053814702aa000c06f8019001606d46f98543000f001400380008033037c0008005184a3434003c019000e0b6a00cc00d056604ac0fd81b100c20102003c00d05de0aca001c005000e000c7418b94800f016c0028001110206d47418b82800700240aa8147014e016c0868005001a001c5b98b9b01a60f0454a836517220bdc00c8171000617c200cc435088a43a45cc40158b3e167450b8a47021a029c0a38155036a27ec55880d302623cfc03e8aa51332002c01389cd1e0e04d41c28aad151e11144ef400b847a002c02983a3073e1662005c02901aa2692004c05b000200144408b35036a2cbc0868009135e0734025800d056a005474182b303f22bcc72d823d1f56002c00f8d7916b9005610b80f71629002e01483830c2e2d9c2378b4d05fa0d84508400980b62cbc0868383000a00040e6804b03d208840fd82171576071459a81b500122d444048b5d1d062bcc11e876500a629741d181968013016c00081c5166a06d40fd8abb042e088c0f48b2f021a012c0038af3047a297430983830eca099417c82f30b022d9c7628b4c800f3a0c002c001039a016c02582b5005607a411081fb007a00240a6800b1a6e001410b83330b0e07140e180270076242c28f803101622a840038b51002a2d7418290e6802b046c3984007804e2c0c2fd85db000d002e4d78e0f1b91001601e8009029a00ac1108377000207ec11181e900b6242c025800d056a34dc10b8d4f0666071428f8031036a02c4550804d00162d745a881b5004e00ec17b836b002a174c0024009805608841bb803d000207ec11181e900b6242c0e6804b001a0ad450b8019159e34dc01382171a9e2cbc03b80910bb618b42f185eb14fa2dec0248c69009a317c02780f10012002c62b82f70d5e0b8c0da847b1a9a30ca005c94503ee07f4209800b0115013e50b83651c4e0c340718d5d0825013618c81a4809300ec0e187fb1626316c1528c5e807b2f0c000802b03f62b140558027044607a402d890b0096003469b8383161601dc04885db0bbe1d0431585ed02e210d401e8177179a06d4024403d80b6000401581fd04420ddc69b8d4f03f62b140f48bc301562c2c03b809112161d042f68171086a07dc006803d001610ba01ec05b12162f0c000802b03f62b1405581e91a6e2c2c03b80910e8217b40b884350bbe18ac2ed8383004e088c025800d007a01262e982f103660acc139883916e2046c1a78182807b070c0da8bfd09062f32015cd3700b601340278bcd036a00f45e1802b158a02ac013890b0092269421a80511f1a25fc8478bfd0a460c541848bf312e616142514051886a353c1678bc31602111c1f98bf680930034159804d00562b1400081cd056a0154024805117e22fcc7c6830517f9015616780c104522c04195833911ca2fda028c2cf039a012432f8bf0809f0714000404d8002071402d804d036a147c02d804d036a070c6508a470002073405c822b1f3214cc1de404d809a016c00080511ac2013c12a81450a3e383c607404f80b600040288dfb04720ad4235804d039a053402a804f0455015605180b90182421c6a7805d16010146026803b0056016c4858001039a012c02885cd1a7e08ac1e780a301820154058814d0666353c5808aa1004e018c0b8805d888e0172031c90b0bde17c43fd8f6b0b0e11bc5a6405584aa071428f405180b60004114804f04aa071404f851e809f013401d802b00b6242c02580b1009e085c0289087029a0ccc5508027002218645ae844d060a3e342c34051809a012c006829b04321dac1498355029a054472281d90325013e114809e809b00ac02d890b00020ad400c8d370002) (ReplayFast.packedGroup 6 0x117c02e403384d6004c01a811d000200cc450839119c605fc2b98362802700d47af843506760e4c31b89410146162c13582f10872102c03582191a060cec27a801307e901ae21c833b086a309c5888b071a0e0fe41f58027011a117c05983a7025101161dc804480bb1304094403180220b5200cc40b003e10fa008c019064a0064018803b002200d47b2806b19fd00c600c8011006a00c41ca8373081e0f141f6839506763d942158bed078203d46108c59028e035a018c019002200c41d7840d064900c600c801100620d0c1dd838d053a02d2018c01900620f2c1b483231b5500c600c831d00620d1c6d586510c8602b41264031853e03bc01883ab09aa07aa00cc3b5002200d4048805d06ce00641e982b880230044082801480bb0c7415c401180ba0044014405d80ce017204cc3eb1b0d0246211801e8117246c00a4083836e361c08f831a80ff000c48d406786760c9201dc047067600960d3832480130af40048067008604ac217807f0006019c01d8d3d013a00947274009857a00240458015043e08840d7808301bd022e0338e0f0012027435b407f9c1e019e14384e309b60a1411a8d1f0b3e022c09d807b0fa203cc033807e81170a1c7418e490fa1012614d80090536022c68f8e7b050a08d4021829b0122012409a829315a203cc70f80988117386414d808b1c420aea045c0430536022c06c803a8117029404580fb014e0a6c045818a814f0a6c0458d3d03c1029614d8008813b38846c6809981320ada045c01505360aec0bc826f0536022c61e82bd00660394041810880670ee42c580330215026e1f3811681230abc1548354811703b407440898a4a0312041c0011c9e002c2a8826f03c6163a02dc01f01ee108c210805b1156117406983171f2e029c09e80bb0b463ffc6a7835f024a2a84075800707fe101a02dc513003e124c20584f50b5a1a54334805b12b5007e0688403003e096c00d809d0176116200fc2cf04b6007c7ea8e428103383c01d406b844a0e641d7405d836e0fac7b28d0280b70cdc072403188360484077829f089618243208488805304e42b28224803b010c0358179005204fc0408f070052000c00e834b009d0076070800300d605e4040805b00ba0744701896f013e0284054803100d2007408c84c280bb02047838d4f0053074c03585b902f202042cd80290266036c005402980d605e4014805d0116016c05886e080bb074c03585b90b36011c02d81790052117402e83cc805300a403581d30b7205e4023859b073501e6001804e8053011c09980cd010607940358453009e030c014800a80d7020416b8079000601aa023c0470846000c044808105ae01ae05483c3023a002a023c0e1029e010c001809100d60f64213804700b6166c00485b9001610ec06d903f015501ae0488427008e026c03582ba813703840a7859b0b720ecc2ec900a80d702442138f0d1a9e024403d80e1029e000c023805b0b36027c035806920a202ec063843b0af604ec05283d50489024602d8ffb00b6024404d81270356155407c83e91e721364081412780f2053c0238e0307b504662bd81be8137171406480f5029100ee01d81308123011c03c814f0122026c1ed40918782016c7fd404780b63fec07083928077046401d8afb02aa2ed2002c0051349009600a8235083203cc1e08e5f1ace049c11a8043004a011c16580510c060242098c131031d005600a8139914e15ac1d540158aca005209ac2af09ed04be0008478825b04b4218812f026319e40b2412f886204b40c741299696013a055c04f01562afa091cb6b023708042d78198823300ec0ab816b15e9045e1ab84110545044e1a885d71e1101361ae842c8013013400440118a460042088c28d0011000e0018008821b148c85141098a460e22016c52300590416291838e806f00dc0044103830e0022067c0cf0011005e00b80088203084c00440fb8a460eda07bc523039503c613c800881db09d400440e9858e0022072c5230541038e176800881c3038400440df8a460cba06ac0ed0011034e2918e24806300c400440c795960022060caa7001102f613d800881633c4400440aba0820022054c8b90011029e2918a588147148c1a640998a461732048c5231ae1022e4b3800881132484004402b80560022043d053001100be0178008810b09f400440819c0a002203ed027001101e67d8800880ef378c00440758aae0022039cdcd001101be372800880c710a40044061895e002202fc4ab0011017629b800880b7147400440598a0e002202ac5030011014e25c800880a3148c290404f8a8e0022026c00305790126154876a808f08d411982e70d55010e1588ead0576397c7108e190df60f7410640418232085201ec551039100ee0b48042806f000c6e6403180061fc2015c003217d00a60eb8414804f16741f5401988160b5a00ac5610449002600488a48023064400084551ede109c8088e19026e0b041a280c3010d003e077825904ba002e00582c0801315ac17f40079236000461e400582de354a001c009000e003c001814f000a000400882af07e62132004c00103c2001c0078003029e001400082af00b200ec1c94007801e000c0a78005044608a4000853b0a6a002400380410b3a01fc0838e83055e110c67183f30195001e004800f0006053c0028001055e))) (q (ReplayFast.packedGroup 6 0x13c0158063004e366411a82450b1e02fc09d400f80020d440018010801b000400181b7001a021c007801b00230fa4095802c801b002c137826d001a06dc2c4801b000203e401283db020200cc0d5812b004d00160088005006a0084012801d002e012454486550081005e0108025055e005c1bf87bb049d005e0128021055e2a2432a80350ae6005a00ec029000a00d40008021078a0ab40058e4504ba1a4c3058257033e06840378370802f01141264011800200140128007002e00841578181087a15942e381210739003e55b800d08e9001601c8001002207a411c8021004a0014007812b00923b84005861b04ba14ac037802f0a320074349860b08c6095c0d08404803b008420b815f1bba0f42007c001000a0094010841700060044157800f079640ac6d885710d3220b46ee807d07a1003e01081e9047200743488d25001d007600080250042057c28880bd0ae20942002c0110002000c0f48239018a00140958ee10096002c0f781f30a5630346178ad3028e3acc5984005804a008420b82af000a1a446928ef90ace0e72008c267005200840128519082e16b4349860b0002016401b831f04720d9c35883af002208942b78250800b16c40104001800a00040104005803a000615780050002144c011400580020cec00f83fd007613cc28980150b020a6c20b8cc905a215ac69c836f15ba1a4c0b6816f060a18ec334860b0c860cc469a856d038200f41d480051d12209a01ec03f0e1100ee00f8001002a15e401d829b1ab61a5433483fd06763bec249858f072e105c69c403b8002144c157802399921a5433482bd043234d200fc001082e10d47b280671a0a00f41f9803a801f011c1da4001804a003c0688023075e0094007800b04ba000400f840b054e008c2d986930c163a241b34039802a001c1d64023802a009400780d10026039419b801f0816000415380070ada16cc34a86930cd2182c1a484930b2e09742b580391d121f7a007c015000e010c169804305710006011804d00260004007801500b6165c12e8051040a407c40d40518d26182c2b5881910ce0abc7444023809a000400a817b00450136000800f002a001c02180d1021d003e021824306690006021800104860ae2000c0430a260de40688001071a0abc1e585b50d26182c0074047875a40ac133404582420262021c1a9083a0d9c0dc822480830f241f580828047004c0118456807b006c54d802508760dec580800b00f6050c11b87ae8077143c7418c5b184604ec0a3807b16b100e62b687b68033000c03f804f1d7e10ea000c001003100d6000809a80670004096403180022092016c0012089009e00082b280470004219402180020b5200ec00109d9006e0008430802301d405e800300c2013c38d805500e60c1c26f857900ee117c09d814308a20f6408940018022000407080288023000400e801101c2053a008c00101c2010c000804700ca158446188a710c6059c000801d0006033c0ee83a50ed50006025800103220052000c0010116009c048803b0022006c01081371eca00b421380231b6500b601380910022006c0108f65026e00ec01c40239e1a002a010c02700220244010842707b2008c00080cb1e0e041a011c027004602447b2803b0065006e01180270b3601ec04f80a11a6e392407f806900360c8408d4011804e024402180111eca00ec68183fd0069009e2d580430062009c021803d005a00d60b0885a805b00d40388179005a002c78680970b4500f619d803d004e10d4215802180460104010813880830644705800116d500f62798027006a023c28a80410c7a19fc032890d0a4d009e01180430b3615f40138435007a023c049807b002213d419d8f650a2a010431e867f00ca149c2498591015e04546d94041867613d483582d2807b009c21a833b00463d9401980011a6e2ec2019c59b04022e2c06281c5193a083c5ac80a1013e392400d80690245009e01381050086069c00840278046053c40981e500da36145b4800a8047010c2d58031008625dc1f7402180861584008401380160036006811d1ebe004c0068f5f00f20034010811d062a0e841df845301e214b2010c00d023a0084011831507420efc22980f118fe1d72011c00d1ebe01e2010c00d023a3d7c009cfa700f100367af8013023a0e840108393089e100c01a8e65001a04bc0c54021823a004c1d080351ebe162c010859f092e00240008c27016634440a8827f025611e4227804c8043047400983a11ebe0084201817b089e01140188023000202e433a402387ca11e2010c021023a09b431b87310b16004c01a8f5f036e167424b80230002009c1ec8080804f000413580410b3a04ec06481ff07aa0f5c16e8353007a039c02840238b16004c0db859d092e04741d08f5f004e008c23c4027823a004c1d0858b036e167424b8f5f0f0100862c5811d00260e847af81b70b3a125c0108c2701660aac011c3f31a21008631b810c8027047400983c306223e9c7af87af0042037403d858716020f740444021823a3f64009c26b002602fc0854013806609ac136858b002600d47af8b11004e01141dc805d090a30fc5e0802100463f6c03584d7153611cc1958195012a2b5a035c15d057a11b409f405d9ebe309c196832715ae02dc5ac8a9b092e053405940279ebe22844a080270622) (q (ReplayFast.packedGroup 2 0x340128019000a09bc1fe800f000e000c013831b040e077c6c68f9d0286084406080aa801f0004137800700c6162404280fd1f110036000800d0af2002c1378063036e0d44007805300be16341f083e302c63a2c17583f30439003e000800d036e0d4400185790016013c043800f07e6380c02b80010006) (ReplayFast.packedGroup 1 0x10006001400a80d50026038a002c0150002000c088800a800700540028025001a0ff400180090062338a001c0010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22783 : (runProg 6 (evenMask 217) (s22783,get4 s22783 0) p22783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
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
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h38 h39 h58 h64 h78 h80 h87 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have good : Claims4 f s22783 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5403,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1123 u94 94),(R Z6302 u80 80),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2377,(R Z7298 u80 80),Z2377,Z2377⟩,Z3540⟩,⟨⟨(R u65 Z208 65),Z5560,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1487,(R (R Z6628 u64 64) u128 128),Z1487,Z1487⟩,⟨Z2645,(R Z7525 u94 94),Z2645,Z2645⟩,Z3854⟩,⟨⟨(R u4 Z551 4),(R Z5765 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u4 Z1836 4),Z6911,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 (R u38 Z2763 38) 53),Z7837,(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩,(R (R Z4546 u39 39) u103 103)⟩,⟨⟨Z879,Z5954,Z879,Z879⟩,⟨Z2228,(R (R Z7094 u64 64) u128 128),Z2228,Z2228⟩,Z3052,(R (R (R Z5138 u39 39) u103 103) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5428 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1222 96),Z6370,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2428,Z7385,Z2428,Z2428⟩,Z3595⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z5710 u39 39) u103 103) u106 106),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1566,Z6682,Z1566,Z1566⟩,⟨Z2689,(R (R Z7632 u64 64) u128 128),Z2689,Z2689⟩,Z4135⟩,⟨⟨(R u15 Z615 15),(R Z5783 u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u117 Z1917 117),(R Z6937 u80 80),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R (R Z2857 u87 87) u103 103),Z4599⟩,⟨⟨(R u23 Z935 23),(R Z6042 u80 80),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z2254,(R Z7178 u94 94),Z2254,Z2254⟩,Z3158,Z5170⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5482 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1305,Z6440,Z1305,Z1305⟩,⟨Z2463,(R (R Z7449 u80 80) u94 94),Z2463,Z2463⟩,Z3718⟩,⟨⟨(R u68 Z379 68),(R (R Z5728 u39 39) u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R Z6747 u64 64) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2715,(R (R Z7729 u64 64) u128 128),Z2715,Z2715⟩,Z4298⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z5822,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z2073,(R Z6998 u94 94),Z2073,Z2073⟩,(R Z2907 u128 128),Z4686⟩,⟨⟨(R u4 Z989 4),Z6142,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2291 u106 106),(R Z7200 u80 80),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R Z3260 u128 128),(R (R Z5329 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5538 u39 39) u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1415 u32 32),Z6526,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7483 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3787⟩,⟨⟨(R Z461 u14 14),(R (R Z5747 u39 39) u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1787 u39 39),(R (R Z6862 u64 64) u128 128),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2744 117),(R (R Z7790 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z4398⟩,⟨⟨(R u15 Z720 15),Z5851,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z2151,(R (R Z7033 u64 64) u128 128),Z2151,Z2151⟩,(R u58 (R u57 Z2947 57) 58),Z5081⟩,⟨⟨(R u117 Z1058 117),Z6218,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2342,Z7261,Z2342,Z2342⟩,Z3413,(R Z5374 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5407,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1127 u94 94),(R Z6322 u80 80),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7304 u80 80),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3574⟩,⟨⟨(R u65 Z218 65),Z5571,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1498 u94 94),Z6642,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2659,(R (R Z7560 u64 64) u128 128),Z2659,Z2659⟩,Z3873⟩,⟨⟨(R u4 Z560 4),(R Z5770 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u68 Z1851 68),Z6915,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2784 117),Z7843,(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4555 u106 106)⟩,⟨⟨Z890,Z5982,Z890,Z890⟩,⟨Z2235,(R (R Z7127 u64 64) u128 128),Z2235,Z2235⟩,Z3087,(R (R Z5145 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5455 u39 39) u91 91) u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 Z1228 96),(R (R Z6398 u64 64) u128 128),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2448 u103 103),(R (R Z7394 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3602⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5715 u39 39) u103 103) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u23 (R u15 Z1570 15) 23),Z6694,(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨Z2694,(R (R Z7666 u64 64) u128 128),Z2694,Z2694⟩,Z4168⟩,⟨⟨(R u78 Z634 78),(R Z5787 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u38 Z1937 38),(R Z6942 u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R Z2881 u64 64),Z4620⟩,⟨⟨(R Z967 u91 91),Z6092,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2266,Z7184,Z2266,Z2266⟩,(R (R (R Z3207 u94 94) u122 122) u128 128),Z5181⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z5498 u91 91),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1328,(R Z6454 u94 94),Z1328,Z1328⟩,⟨Z2472,(R Z7457 u80 80),Z2472,Z2472⟩,Z3727⟩,⟨⟨(R u1 Z392 1),(R (R Z5732 u39 39) u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1694 65),(R (R Z6783 u80 80) u94 94),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2724 53),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R Z4316 u91 91)⟩,⟨⟨(R u15 Z708 15),Z5827,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R Z2079 u102 102) u103 103),Z7006,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,(R Z2911 u128 128),Z4694⟩,⟨⟨(R u68 Z1004 68),Z6162,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2295,(R (R Z7214 u64 64) u128 128),Z2295,Z2295⟩,Z3337,Z5333⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5544 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1432 96),(R Z6538 u94 94),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2576,(R (R (R Z7488 u64 64) u80 80) u128 128),Z2576,Z2576⟩,Z3799⟩,⟨⟨(R u78 Z478 78),(R (R Z5751 u39 39) u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1813 u103 103),(R (R Z6880 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2750 117),Z7803,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z4410⟩,⟨⟨(R u15 Z724 15),Z5858,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z2196,(R Z7038 u80 80),Z2196,Z2196⟩,(R u58 (R u57 Z2951 57) 58),Z5087⟩,⟨⟨Z1076,(R (R Z6232 u64 64) u128 128),Z1076,Z1076⟩,⟨Z2347,(R (R Z7277 u64 64) u128 128),Z2347,Z2347⟩,Z3422,(R Z5378 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5412,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1137 23),(R Z6338 u80 80),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R u15 Z2405 15),(R (R Z7342 u64 64) u128 128),(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3581⟩,⟨⟨(R Z249 u14 14),Z5576,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1509,Z6654,Z1509,Z1509⟩,⟨Z2665,(R (R Z7577 u64 64) u128 128),Z2665,Z2665⟩,Z3882⟩,⟨⟨(R u4 Z566 4),(R Z5775 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1859 68),Z6924,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,(R (R Z7851 u64 64) u128 128),Z2806,Z2806⟩,(R Z4567 u106 106)⟩,⟨⟨Z903,Z6006,Z903,Z903⟩,⟨Z2239,(R (R Z7157 u64 64) u128 128),Z2239,Z2239⟩,(R (R Z3100 u122 122) u128 128),(R Z5150 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5461 u39 39) u91 91) u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1271 121),(R Z6410 u94 94),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z7420 u80 80),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3637⟩,⟨⟨(R u4 Z351 4),(R (R Z5719 u39 39) u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1583 96),(R (R Z6708 u64 64) u128 128),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2704,(R (R Z7684 u64 64) u128 128),Z2704,Z2704⟩,Z4178⟩,⟨⟨(R Z651 u79 79),Z5800,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u38 Z1946 38),(R (R Z6958 u64 64) u128 128),(R u38 Z1946 38),(R u38 Z1946 38)⟩,Z2891,Z4674⟩,⟨⟨(R u4 Z973 4),Z6102,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2274,(R Z7191 u80 80),Z2274,Z2274⟩,(R (R (R Z3234 u59 59) u61 61) u64 64),Z5191⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5506 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6484,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2482,(R Z7462 u80 80),Z2482,Z2482⟩,Z3737⟩,⟨⟨(R u65 Z422 65),(R (R Z5738 u39 39) u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1706,Z6800,Z1706,Z1706⟩,⟨(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R (R Z7762 u64 64) u94 94) u128 128),(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩,(R Z4352 u91 91)⟩,⟨⟨(R u15 Z712 15),Z5835,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u121 Z2121 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2938 121),Z4706⟩,⟨⟨(R u68 Z1012 68),(R Z6174 u80 80),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2320 u41 41) u61 61),Z7245,(R (R Z2320 u41 41) u61 61),(R (R Z2320 u41 41) u61 61)⟩,Z3352,Z5339⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5549 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1444 u91 91),(R (R (R Z6566 u64 64) u94 94) u128 128),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2607 u122 122),Z7501,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3808⟩,⟨⟨Z517,(R Z5755 u106 106),Z517,Z517⟩,⟨Z1818,Z6895,Z1818,Z1818⟩,⟨(R u53 Z2754 53),Z7810,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R (R Z4524 u39 39) u103 103)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5862,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z2215 u41 41) u59 59),(R (R Z7052 u64 64) u128 128),(R (R Z2215 u41 41) u59 59),(R (R Z2215 u41 41) u59 59)⟩,(R u58 (R u57 Z2955 57) 58),(R Z5101 u91 91)⟩,⟨⟨Z1088,Z6258,Z1088,Z1088⟩,⟨Z2351,(R (R Z7282 u64 64) u128 128),Z2351,Z2351⟩,Z3472,Z5383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5421 u91 91) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1182,Z6350,Z1182,Z1182⟩,⟨Z2413,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2413,Z2413⟩,Z3586⟩,⟨⟨(R u23 (R u15 Z289 15) 23),Z5585,(R u23 (R u15 Z289 15) 23),(R u23 (R u15 Z289 15) 23)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z6670 u64 64) u128 128),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2671,(R (R Z7604 u64 64) u128 128),Z2671,Z2671⟩,Z3886⟩,⟨⟨(R u68 Z586 68),(R Z5779 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u68 Z1864 68),(R (R Z6931 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 (R u23 Z2821 23) 53),(R Z4580 u106 106)⟩,⟨⟨Z914,(R (R Z6028 u64 64) u128 128),Z914,Z914⟩,⟨Z2243,(R (R Z7169 u64 64) u128 128),Z2243,Z2243⟩,(R u121 (R u117 Z3136 117) 121),(R Z5156 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5466 u91 91) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1288,Z6424,Z1288,Z1288⟩,⟨Z2456,(R (R (R Z7443 u64 64) u80 80) u128 128),Z2456,Z2456⟩,Z3671⟩,⟨⟨(R u68 Z366 68),(R (R Z5724 u39 39) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6725,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2709,(R (R (R Z7696 u64 64) u94 94) u128 128),Z2709,Z2709⟩,Z4286⟩,⟨⟨(R u78 Z696 78),Z5815,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u38 Z2042 38),Z6986,(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z2898,Z4680⟩,⟨⟨(R u4 Z982 4),Z6122,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2285,(R Z7196 u80 80),Z2285,Z2285⟩,Z3256,(R Z5320 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5533 u39 39) u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1364 u25 25) u59 59),(R Z6494 u94 94),(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7476 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3756⟩,⟨⟨(R u65 Z430 65),(R (R Z5742 u39 39) u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z6838 u64 64) u128 128),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u117 Z2740 117),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4366 u91 91)⟩,⟨⟨(R u15 Z716 15),Z5842,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u121 Z2128 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2942 121),Z5074⟩,⟨⟨(R u53 (R u23 Z1027 23) 53),Z6188,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z2325,(R Z7253 u94 94),Z2325,Z2325⟩,Z3373,(R (R Z5369 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5555,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1471 u61 61),(R (R Z6598 u64 64) u128 128),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2611 u122 122),Z7516,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3827⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5761 u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u4 Z1828 4),(R Z6907 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 (R u38 Z2759 38) 53),(R (R Z7817 u64 64) u128 128),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩,(R (R Z4538 u39 39) u103 103)⟩,⟨⟨(R u65 Z843 65),Z5867,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2221,(R Z7079 u80 80),Z2221,Z2221⟩,(R u121 Z3028 121),Z5107⟩,⟨⟨Z1105,(R (R Z6290 u64 64) u128 128),Z1105,Z1105⟩,⟨(R u38 Z2359 38),Z7290,(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3498,Z5396⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5404,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1124 u94 94),(R Z6306 u80 80),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u78 Z2378 78),(R Z7299 u80 80),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3543⟩,⟨⟨(R u65 Z212 65),Z5564,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1495 u94 94),Z6630,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2646,(R (R (R Z7530 u64 64) u94 94) u128 128),Z2646,Z2646⟩,Z3861⟩,⟨⟨(R u4 Z554 4),(R Z5766 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1837 4),Z6912,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2780 117),(R (R Z7839 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R (R Z4548 u39 39) u103 103)⟩,⟨⟨Z882,(R Z5970 u80 80),Z882,Z882⟩,⟨Z2230,(R (R Z7106 u64 64) u128 128),Z2230,Z2230⟩,(R u58 Z3068 58),(R (R Z5140 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5429 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z1223 96),Z6378,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2430,(R (R Z7387 u64 64) u128 128),Z2430,Z2430⟩,Z3596⟩,⟨⟨Z334,(R (R (R Z5712 u39 39) u103 103) u106 106),Z334,Z334⟩,⟨(R u23 (R u15 Z1567 15) 23),(R (R Z6686 u64 64) u128 128),(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨Z2691,Z7641,Z2691,Z2691⟩,(R (R Z4148 u39 39) u103 103)⟩,⟨⟨(R u78 Z631 78),(R Z5784 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6938 u80 80),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,Z2859,Z4600⟩,⟨⟨Z941,Z6050,Z941,Z941⟩,⟨Z2256,Z7179,Z2256,Z2256⟩,(R (R Z3182 u61 61) u64 64),Z5174⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5486 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1316,Z6442,Z1316,Z1316⟩,⟨Z2465,(R (R Z7450 u80 80) u94 94),Z2465,Z2465⟩,Z3719⟩,⟨⟨(R Z384 u80 80),(R (R Z5729 u39 39) u103 103),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u1 Z1663 1),(R Z6749 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2716,(R (R Z7731 u64 64) u128 128),Z2716,Z2716⟩,Z4302⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z5823,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z2076,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2076,Z2076⟩,Z2908,Z4688⟩,⟨⟨(R u4 Z990 4),Z6146,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2292 u106 106),(R (R (R Z7201 u64 64) u80 80) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R Z3261 u128 128),(R Z5330 u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5539 u39 39) u103 103),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1419 u32 32),(R (R Z6530 u64 64) u128 128),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7485 u64 64) u80 80) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3789⟩,⟨⟨(R Z462 u14 14),(R (R Z5748 u39 39) u103 103),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1789,Z6871,Z1789,Z1789⟩,⟨(R u117 Z2745 117),(R (R Z7793 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z4400⟩,⟨⟨(R u15 Z721 15),Z5852,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z2154,Z7034,Z2154,Z2154⟩,(R u58 (R u57 Z2948 57) 58),Z5082⟩,⟨⟨(R u117 Z1059 117),Z6222,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2344,Z7262,Z2344,Z2344⟩,Z3415,(R Z5375 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5408,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1128 u94 94),(R Z6326 u80 80),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2401,(R (R (R Z7306 u64 64) u80 80) u128 128),Z2401,Z2401⟩,Z3575⟩,⟨⟨(R u65 Z219 65),Z5573,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1499,Z6646,Z1499,Z1499⟩,⟨Z2660,(R (R Z7565 u64 64) u128 128),Z2660,Z2660⟩,Z3875⟩,⟨⟨(R u4 Z561 4),(R Z5772 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1853 68),(R (R Z6916 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2786 117),(R (R Z7845 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4556 u106 106)⟩,⟨⟨Z895,Z5986,Z895,Z895⟩,⟨Z2236,(R Z7131 u94 94),Z2236,Z2236⟩,Z3088,(R (R Z5146 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5457 u39 39) u91 91) u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1231 u87 87),(R (R Z6400 u64 64) u128 128),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z7396 u64 64) u128 128),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3603⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5716 u39 39) u103 103) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u23 Z1571 23),(R (R Z6698 u64 64) u128 128),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2697,(R (R Z7677 u64 64) u128 128),Z2697,Z2697⟩,Z4170⟩,⟨⟨(R u78 Z635 78),(R Z5788 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u38 Z1939 38),(R Z6943 u80 80),(R u38 Z1939 38),(R u38 Z1939 38)⟩,Z2882,Z4628⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z6094,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2267,Z7185,Z2267,Z2267⟩,Z3211,Z5182⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5501 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6468,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R Z2475 u64 64),(R Z7458 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3729⟩,⟨⟨(R u65 Z415 65),(R (R Z5735 u39 39) u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1698 65),(R Z6787 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2728 53),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R (R (R Z4328 u39 39) u91 91) u103 103)⟩,⟨⟨(R u15 Z709 15),Z5830,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R Z2080 u102 102) u103 103),(R (R Z7008 u64 64) u128 128),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,(R u121 Z2935 121),Z4696⟩,⟨⟨(R u68 Z1006 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2316 u41 41) u61 61),(R Z7217 u94 94),(R (R Z2316 u41 41) u61 61),(R (R Z2316 u41 41) u61 61)⟩,Z3339,Z5334⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5545 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1433 96),(R Z6546 u94 94),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2598,(R Z7491 u94 94),Z2598,Z2598⟩,Z3801⟩,⟨⟨(R Z490 u106 106),(R (R Z5752 u39 39) u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1814 u103 103),(R (R Z6883 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2751 117),Z7805,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4414⟩,⟨⟨(R u15 Z725 15),Z5859,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z2198,Z7042,Z2198,Z2198⟩,(R u58 (R u57 Z2952 57) 58),(R (R (R Z5091 u39 39) u91 91) u103 103)⟩,⟨⟨Z1079,(R Z6234 u80 80),Z1079,Z1079⟩,⟨Z2348,Z7279,Z2348,Z2348⟩,Z3425,(R Z5379 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5414,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1146 23),(R Z6342 u80 80),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2407,(R (R Z7352 u64 64) u128 128),Z2407,Z2407⟩,Z3582⟩,⟨⟨(R u78 Z262 78),Z5582,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1518,Z6658,Z1518,Z1518⟩,⟨Z2666,Z7586,Z2666,Z2666⟩,Z3883⟩,⟨⟨(R u68 Z574 68),(R Z5776 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u68 Z1860 68),Z6927,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2808 53),(R (R Z7852 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4568 u106 106)⟩,⟨⟨Z908,Z6010,Z908,Z908⟩,⟨Z2240,(R (R Z7162 u64 64) u128 128),Z2240,Z2240⟩,(R (R Z3101 u122 122) u128 128),(R Z5153 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5462 u39 39) u91 91) u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1279 121),Z6414,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R (R Z7422 u64 64) u80 80) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3642⟩,⟨⟨(R u4 Z352 4),(R (R Z5721 u39 39) u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z6710 u64 64) u128 128),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2705,(R (R Z7686 u64 64) u128 128),Z2705,Z2705⟩,(R (R Z4270 u39 39) u103 103)⟩,⟨⟨(R u78 Z683 78),Z5811,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u38 Z1948 38),Z6965,(R u38 Z1948 38),(R u38 Z1948 38)⟩,Z2892,Z4676⟩,⟨⟨(R u4 Z976 4),(R Z6110 u80 80),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2275,(R (R Z7192 u80 80) u94 94),Z2275,Z2275⟩,(R (R Z3235 u61 61) u64 64),Z5192⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5507 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6486,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2485,(R (R (R Z7467 u64 64) u80 80) u128 128),Z2485,Z2485⟩,Z3738⟩,⟨⟨(R u65 Z424 65),(R (R Z5739 u39 39) u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1712,(R (R Z6805 u64 64) u128 128),Z1712,Z1712⟩,⟨(R u117 Z2737 117),(R Z7763 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4354 u91 91)⟩,⟨⟨(R u15 Z713 15),Z5837,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u121 Z2123 121),Z7022,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2939 121),Z4708⟩,⟨⟨(R u68 Z1013 68),Z6178,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2321 u41 41) u61 61),(R (R Z7247 u64 64) u128 128),(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,Z3353,(R (R (R Z5363 u39 39) u103 103) u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5550 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1447,(R (R (R Z6568 u64 64) u94 94) u128 128),Z1447,Z1447⟩,⟨(R Z2608 u122 122),Z7510,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3809⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5757 u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u4 Z1822 4),(R (R Z6900 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2755 53),(R (R Z7811 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R (R Z4528 u39 39) u103 103)⟩,⟨⟨Z811,Z5864,Z811,Z811⟩,⟨Z2216,(R (R Z7067 u64 64) u128 128),Z2216,Z2216⟩,(R u58 (R u57 Z2956 57) 58),(R (R Z5104 u39 39) u103 103)⟩,⟨⟨Z1090,Z6274,Z1090,Z1090⟩,⟨(R u38 Z2353 38),(R (R Z7286 u64 64) u128 128),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3489,Z5386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5422 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1186 23),Z6354,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u15 Z2414 15),Z7365,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3591⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z5586,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1553,(R (R Z6672 u64 64) u128 128),Z1553,Z1553⟩,⟨Z2677,Z7619,Z2677,Z2677⟩,Z4126⟩,⟨⟨(R u68 Z587 68),(R Z5780 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1865,(R Z6933 u80 80),Z1865,Z1865⟩,(R u117 Z2833 117),(R Z4582 u106 106)⟩,⟨⟨Z915,Z6034,Z915,Z915⟩,⟨Z2245,(R (R Z7171 u64 64) u128 128),Z2245,Z2245⟩,(R u121 (R u117 Z3142 117) 121),Z5158⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5471 u91 91) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1299,Z6426,Z1299,Z1299⟩,⟨Z2458,(R (R Z7444 u80 80) u94 94),Z2458,Z2458⟩,Z3675⟩,⟨⟨(R u68 Z367 68),(R (R Z5725 u39 39) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R Z6730 u64 64) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2710,Z7719,Z2710,Z2710⟩,Z4290⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z5817,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u38 Z2044 38),Z6989,(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z2901,Z4682⟩,⟨⟨(R u4 Z984 4),Z6126,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2287,(R Z7197 u80 80),Z2287,Z2287⟩,Z3257,(R Z5321 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5535 u39 39) u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1367 u25 25) u59 59),Z6502,(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R (R Z7478 u64 64) u80 80) u128 128),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3758⟩,⟨⟨(R u65 Z431 65),(R (R Z5743 u39 39) u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1762 u106 106),(R (R (R Z6847 u64 64) u94 94) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2741 117),Z7771,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4368 u91 91)⟩,⟨⟨(R u15 Z717 15),Z5843,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z2131 u106 106),Z7028,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2943 121),(R (R Z5077 u39 39) u103 103)⟩,⟨⟨(R u53 Z1032 53),Z6206,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2328,(R Z7254 u94 94),Z2328,Z2328⟩,Z3375,(R (R Z5370 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5556,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1472 u25 25) u61 61),Z6606,(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,⟨Z2613,Z7520,Z2613,Z2613⟩,Z3829⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5762 u106 106),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u4 Z1831 4),Z6908,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2760 53),Z7827,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R Z4540 u39 39) u103 103)⟩,⟨⟨(R u65 Z845 65),Z5868,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2222,(R (R (R Z7081 u64 64) u80 80) u128 128),Z2222,Z2222⟩,(R u121 Z3036 121),Z5108⟩,⟨⟨Z1114,(R (R Z6292 u64 64) u128 128),Z1114,Z1114⟩,⟨Z2360,(R (R Z7291 u64 64) u128 128),Z2360,Z2360⟩,Z3505,Z5397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5405,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1125,(R (R Z6310 u80 80) u94 94),Z1125,Z1125⟩,⟨(R u78 Z2384 78),(R Z7302 u80 80),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3546⟩,⟨⟨(R u65 Z213 65),Z5566,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1496 u94 94),Z6634,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2649,Z7534,Z2649,Z2649⟩,Z3866⟩,⟨⟨(R u4 Z555 4),(R Z5767 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1838 4),Z6913,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2781 117),(R (R Z7841 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,(R (R Z4550 u39 39) u103 103)⟩,⟨⟨Z885,Z5974,Z885,Z885⟩,⟨Z2233,(R (R Z7117 u64 64) u128 128),Z2233,Z2233⟩,Z3072,(R (R Z5141 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5430 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1224,Z6386,Z1224,Z1224⟩,⟨Z2433,(R (R Z7391 u64 64) u128 128),Z2433,Z2433⟩,Z3599⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5713 u39 39) u103 103) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u23 Z1568 23),(R (R Z6688 u64 64) u128 128),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2692,(R (R (R Z7651 u64 64) u94 94) u128 128),Z2692,Z2692⟩,(R Z4150 u106 106)⟩,⟨⟨(R u78 Z632 78),(R Z5785 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u38 Z1926 38),(R Z6940 u80 80),(R u38 Z1926 38),(R u38 Z1926 38)⟩,Z2878,Z4604⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z6076,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2259,Z7180,Z2259,Z2259⟩,(R (R Z3205 u122 122) u128 128),Z5176⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5492 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1317,(R (R Z6446 u64 64) u128 128),Z1317,Z1317⟩,⟨Z2467,(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),Z2467,Z2467⟩,Z3724⟩,⟨⟨Z387,(R (R Z5730 u39 39) u103 103),Z387,Z387⟩,⟨(R u65 Z1689 65),(R (R Z6763 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2717,(R Z7738 u94 94),Z2717,Z2717⟩,Z4307⟩,⟨⟨(R u15 Z706 15),Z5824,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z2077 u102 102) u103 103),Z7004,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,(R Z2909 u128 128),Z4690⟩,⟨⟨(R u68 Z999 68),Z6150,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2293,Z7202,Z2293,Z2293⟩,Z3263,Z5331⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5540 u39 39) u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1420 u32 32),(R (R Z6532 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7486 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3792⟩,⟨⟨(R Z466 u14 14),(R (R Z5749 u39 39) u103 103),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1799,(R (R Z6873 u64 64) u128 128),Z1799,Z1799⟩,⟨(R u117 Z2747 117),(R (R Z7795 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z4404⟩,⟨⟨(R u15 Z722 15),Z5855,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z2189,(R (R Z7035 u64 64) u128 128),Z2189,Z2189⟩,(R u58 (R u57 Z2949 57) 58),Z5084⟩,⟨⟨(R u117 Z1067 117),Z6226,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2345,(R (R Z7264 u64 64) u128 128),Z2345,Z2345⟩,Z3417,(R Z5376 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5409,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1134 23),(R Z6330 u80 80),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2402,(R (R Z7319 u64 64) u128 128),Z2402,Z2402⟩,Z3577⟩,⟨⟨Z225,Z5574,Z225,Z225⟩,⟨Z1505,(R (R Z6650 u64 64) u128 128),Z1505,Z1505⟩,⟨Z2661,Z7567,Z2661,Z2661⟩,Z3880⟩,⟨⟨(R u4 Z563 4),(R Z5773 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1854 68),(R Z6917 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2788 117),(R (R Z7847 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4560 u106 106)⟩,⟨⟨Z897,(R Z5990 u94 94),Z897,Z897⟩,⟨Z2237,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2237,Z2237⟩,Z3098,(R Z5148 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5458 u39 39) u91 91) u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1268 121),Z6402,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2450 u79 79),(R (R Z7397 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3620⟩,⟨⟨(R u4 Z346 4),(R (R Z5717 u39 39) u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u15 Z1572 15),(R (R Z6700 u64 64) u128 128),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2698,(R (R Z7681 u64 64) u128 128),Z2698,Z2698⟩,Z4172⟩,⟨⟨Z644,Z5792,Z644,Z644⟩,⟨(R u38 Z1942 38),(R Z6944 u80 80),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R Z2883 u64 64),Z4652⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z6098 u64 64) u128 128),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2268,(R (R Z7187 u64 64) u128 128),Z2268,Z2268⟩,(R (R (R Z3232 u59 59) u61 61) u64 64),Z5186⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5502 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6470,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R Z2478 u64 64),(R (R (R Z7460 u64 64) u80 80) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3733⟩,⟨⟨(R u65 Z418 65),(R (R Z5736 u39 39) u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1700 65),(R Z6790 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2729 53),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R (R Z4330 u91 91) u106 106)⟩,⟨⟨(R u15 Z710 15),Z5833,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z2081 u103 103),(R (R Z7015 u64 64) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u121 Z2936 121),Z4700⟩,⟨⟨(R u68 Z1008 68),(R (R Z6168 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2318 u41 41) u61 61),(R (R Z7226 u64 64) u128 128),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,Z3341,Z5336⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5547 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1438 96),(R Z6550 u94 94),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2599,Z7499,Z2599,Z2599⟩,Z3803⟩,⟨⟨Z493,(R Z5753 u106 106),Z493,Z493⟩,⟨Z1815,(R Z6886 u80 80),Z1815,Z1815⟩,⟨(R u117 Z2752 117),Z7806,(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R (R (R Z4516 u39 39) u103 103) u106 106)⟩,⟨⟨(R u15 Z765 15),Z5860,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2207,Z7045,Z2207,Z2207⟩,(R u58 (R u57 Z2953 57) 58),(R (R Z5092 u91 91) u106 106)⟩,⟨⟨Z1081,Z6242,Z1081,Z1081⟩,⟨Z2349,Z7280,Z2349,Z2349⟩,Z3470,(R Z5380 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5417,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1151 23),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u15 Z2408 15),(R Z7353 u94 94),(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3583⟩,⟨⟨(R u78 Z268 78),Z5583,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6662,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2667,(R Z7592 u94 94),Z2667,Z2667⟩,Z3884⟩,⟨⟨(R u68 Z580 68),(R Z5777 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u68 Z1862 68),Z6928,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 (R u23 Z2810 23) 53),(R Z4572 u106 106)⟩,⟨⟨Z911,Z6014,Z911,Z911⟩,⟨Z2241,(R (R Z7166 u64 64) u128 128),Z2241,Z2241⟩,(R Z3102 u122 122),(R Z5154 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5464 u91 91) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1280 121),Z6418,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,(R (R (R Z7433 u64 64) u80 80) u128 128),Z2454,Z2454⟩,Z3645⟩,⟨⟨(R u4 Z353 4),(R (R Z5722 u39 39) u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1637 96),(R (R Z6712 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2706,(R Z7691 u94 94),Z2706,Z2706⟩,(R (R Z4272 u39 39) u103 103)⟩,⟨⟨(R u78 Z685 78),Z5813,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u38 Z1950 38),(R (R Z6970 u64 64) u128 128),(R u38 Z1950 38),(R u38 Z1950 38)⟩,Z2895,Z4678⟩,⟨⟨(R u4 Z978 4),Z6114,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2276,(R Z7193 u80 80),Z2276,Z2276⟩,(R (R Z3237 u59 59) u61 61),(R (R (R Z5316 u39 39) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5508 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1349,(R (R Z6490 u64 64) u128 128),Z1349,Z1349⟩,⟨Z2491,(R Z7468 u80 80),Z2491,Z2491⟩,Z3739⟩,⟨⟨(R u65 Z427 65),(R (R Z5740 u39 39) u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u38 Z1729 38),(R (R Z6817 u64 64) u128 128),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u117 Z2738 117),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z4358 u91 91)⟩,⟨⟨(R u15 Z714 15),Z5838,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u121 Z2125 121),Z7023,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2940 121),Z4722⟩,⟨⟨(R u68 Z1015 68),Z6182,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2322,(R Z7248 u94 94),Z2322,Z2322⟩,Z3355,(R (R Z5365 u39 39) u103 103)⟩⟩,⟨⟨⟨Z175,Z5552,Z175,Z175⟩,⟨(R (R Z1469 u25 25) u61 61),Z6578,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨Z2609,(R (R Z7511 u64 64) u128 128),Z2609,Z2609⟩,Z3823⟩,⟨⟨(R Z541 u79 79),(R Z5759 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u4 Z1825 4),(R Z6902 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 (R u38 Z2756 38) 53),Z7812,(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,(R (R Z4532 u39 39) u103 103)⟩,⟨⟨(R u1 Z814 1),Z5865,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2217,(R Z7071 u80 80),Z2217,Z2217⟩,(R u121 Z3026 121),(R Z5105 u106 106)⟩,⟨⟨Z1093,Z6278,Z1093,Z1093⟩,⟨Z2354,Z7287,Z2354,Z2354⟩,Z3491,Z5394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5424 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1208 u32 32),Z6358,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u15 Z2417 15),Z7367,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3593⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R (R Z5708 u39 39) u103 103) u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u23 Z1564 23),Z6674,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2679,(R (R Z7622 u64 64) u128 128),Z2679,Z2679⟩,(R Z4130 u91 91)⟩,⟨⟨(R u68 Z592 68),(R Z5781 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R Z6935 u80 80),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,(R u117 Z2834 117),(R Z4584 u106 106)⟩,⟨⟨Z916,Z6036,Z916,Z916⟩,⟨Z2248,(R (R Z7172 u64 64) u128 128),Z2248,Z2248⟩,(R u121 (R u117 Z3148 117) 121),Z5162⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5472 u91 91) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1300,Z6430,Z1300,Z1300⟩,⟨Z2459,(R (R Z7445 u80 80) u94 94),Z2459,Z2459⟩,Z3677⟩,⟨⟨(R u68 Z372 68),(R (R Z5726 u39 39) u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z6736,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2713,(R (R Z7722 u64 64) u128 128),Z2713,Z2713⟩,Z4292⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5819,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u38 Z2046 38),(R (R Z6991 u64 64) u128 128),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z2904,Z4683⟩,⟨⟨(R u4 Z986 4),(R Z6130 u94 94),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2289 u106 106),(R Z7198 u80 80),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R Z3258 u128 128),(R Z5323 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5536 u39 39) u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1394,Z6510,Z1394,Z1394⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z7480 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3762⟩,⟨⟨Z436,(R (R Z5744 u39 39) u103 103),Z436,Z436⟩,⟨(R (R Z1763 u102 102) u106 106),Z6851,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u117 Z2742 117),(R (R Z7786 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R (R Z4380 u39 39) u103 103)⟩,⟨⟨(R u15 Z718 15),Z5845,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z2147,(R (R Z7030 u64 64) u128 128),Z2147,Z2147⟩,(R u121 Z2944 121),(R Z5078 u106 106)⟩,⟨⟨(R u53 (R u23 Z1038 23) 53),Z6210,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z2334,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2334,Z2334⟩,Z3376,(R (R Z5371 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5557,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1473 u25 25) u61 61),Z6622,(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,⟨Z2623,(R (R Z7521 u64 64) u128 128),Z2623,Z2623⟩,Z3830⟩,⟨⟨Z546,(R Z5763 u106 106),Z546,Z546⟩,⟨(R u4 Z1833 4),Z6909,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 (R u38 Z2761 38) 53),Z7835,(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩,(R (R Z4543 u39 39) u103 103)⟩,⟨⟨(R u65 Z851 65),Z5869,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2224,Z7087,Z2224,Z2224⟩,(R u121 Z3037 121),Z5109⟩,⟨⟨Z1115,(R Z6294 u80 80),Z1115,Z1115⟩,⟨(R u38 Z2362 38),(R (R Z7292 u64 64) u128 128),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3538,Z5401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5406,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1126 u94 94),(R Z6318 u80 80),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u78 Z2390 78),(R Z7303 u80 80),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3550⟩,⟨⟨(R u65 Z214 65),Z5570,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1497 u94 94),Z6638,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2658,(R (R Z7545 u64 64) u128 128),Z2658,Z2658⟩,Z3868⟩,⟨⟨(R u4 Z557 4),(R Z5768 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1848 68),Z6914,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2783 117),(R (R Z7842 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R (R Z4552 u39 39) u103 103)⟩,⟨⟨Z888,Z5978,Z888,Z888⟩,⟨Z2234,Z7122,Z2234,Z2234⟩,Z3086,(R (R Z5142 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R (R Z5454 u39 39) u91 91) u103 103) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 Z1226 96),Z6394,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2439,Z7392,Z2439,Z2439⟩,Z3601⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5714 u39 39) u103 103) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u15 Z1569 15),Z6690,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2693,(R (R Z7659 u64 64) u128 128),Z2693,Z2693⟩,Z4166⟩,⟨⟨(R u78 Z633 78),(R Z5786 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u38 Z1935 38),(R Z6941 u80 80),(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R Z2880 u64 64),Z4608⟩,⟨⟨(R Z966 u87 87),Z6078,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2264,Z7183,Z2264,Z2264⟩,(R (R (R Z3206 u94 94) u122 122) u128 128),Z5177⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5493 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1322,(R (R Z6448 u64 64) u128 128),Z1322,Z1322⟩,⟨Z2469,(R Z7456 u80 80),Z2469,Z2469⟩,Z3726⟩,⟨⟨(R u1 Z389 1),(R (R Z5731 u39 39) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1692 65),(R (R Z6778 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2718,(R Z7745 u94 94),Z2718,Z2718⟩,Z4312⟩,⟨⟨(R u15 Z707 15),Z5826,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z2078 u102 102) u103 103),Z7005,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,(R Z2910 u128 128),Z4692⟩,⟨⟨(R u68 Z1002 68),Z6154,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2294 u106 106),(R Z7205 u94 94),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3331,Z5332⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5542 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1431 96),(R Z6534 u94 94),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2560,(R (R (R Z7487 u64 64) u80 80) u128 128),Z2560,Z2560⟩,Z3795⟩,⟨⟨(R u78 Z472 78),(R (R Z5750 u39 39) u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1805,Z6878,Z1805,Z1805⟩,⟨(R u117 Z2748 117),Z7801,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4406⟩,⟨⟨(R u15 Z723 15),Z5856,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z2194,(R (R Z7036 u64 64) u128 128),Z2194,Z2194⟩,(R u58 (R u57 Z2950 57) 58),Z5086⟩,⟨⟨(R u117 Z1069 117),(R (R Z6230 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2346,(R (R Z7271 u64 64) u128 128),Z2346,Z2346⟩,Z3418,(R Z5377 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5411,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1135 23),(R Z6334 u80 80),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2404,(R (R Z7331 u64 64) u128 128),Z2404,Z2404⟩,Z3579⟩,⟨⟨Z228,Z5575,Z228,Z228⟩,⟨Z1507,(R (R Z6652 u64 64) u128 128),Z1507,Z1507⟩,⟨Z2663,Z7576,Z2663,Z2663⟩,Z3881⟩,⟨⟨(R u4 Z564 4),(R Z5774 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1857 68),Z6923,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2805 u102 102),(R (R Z7850 u64 64) u128 128),(R Z2805 u102 102),(R Z2805 u102 102)⟩,(R Z4564 u106 106)⟩,⟨⟨Z899,Z5994,Z899,Z899⟩,⟨Z2238,(R (R Z7151 u64 64) u128 128),Z2238,Z2238⟩,(R (R Z3099 u122 122) u128 128),(R Z5149 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5460 u39 39) u91 91) u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1270 121),Z6406,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R (R Z7410 u64 64) u80 80) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3633⟩,⟨⟨(R u4 Z347 4),(R (R Z5718 u39 39) u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u23 (R u15 Z1573 15) 23),(R (R Z6706 u64 64) u128 128),(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨Z2703,Z7682,Z2703,Z2703⟩,Z4174⟩,⟨⟨Z645,Z5794,Z645,Z645⟩,⟨(R u38 Z1945 38),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u38 Z1945 38),(R u38 Z1945 38)⟩,(R Z2885 u64 64),Z4656⟩,⟨⟨Z970,(R (R Z6100 u64 64) u128 128),Z970,Z970⟩,⟨Z2273,(R Z7189 u80 80),Z2273,Z2273⟩,(R (R (R Z3233 u59 59) u61 61) u64 64),Z5189⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5505 u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1338 u122 122),Z6474,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2481,(R Z7461 u80 80),Z2481,Z2481⟩,Z3735⟩,⟨⟨(R u65 Z421 65),(R (R Z5737 u39 39) u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1703 65),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2735 53),(R Z7760 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4346 u91 91)⟩,⟨⟨(R u15 Z711 15),Z5834,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z2082 u102 102),Z7020,(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u121 Z2937 121),Z4704⟩,⟨⟨(R u68 Z1010 68),Z6170,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2319 u61 61),(R (R Z7237 u64 64) u128 128),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3351,Z5338⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5548 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1439 96),(R Z6562 u94 94),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2602,(R (R Z7500 u64 64) u128 128),Z2602,Z2602⟩,Z3806⟩,⟨⟨(R u15 Z512 15),(R Z5754 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1816 u103 103),Z6893,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2753,(R (R Z7807 u64 64) u128 128),Z2753,Z2753⟩,(R (R Z4520 u39 39) u103 103)⟩,⟨⟨(R u15 Z767 15),Z5861,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2212 u41 41) u59 59),Z7047,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,(R u58 (R u57 Z2954 57) 58),(R Z5095 u91 91)⟩,⟨⟨Z1087,Z6246,Z1087,Z1087⟩,⟨(R u38 Z2350 38),Z7281,(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3471,(R Z5381 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5420 u39 39) u91 91) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1153 23),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u15 Z2411 15),(R Z7359 u94 94),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3585⟩,⟨⟨(R Z277 u102 102),Z5584,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R (R Z1523 u14 14) u32 32),Z6666,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2668,(R (R (R Z7596 u64 64) u94 94) u128 128),Z2668,Z2668⟩,Z3885⟩,⟨⟨(R u68 Z581 68),(R Z5778 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1863 68),Z6929,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 (R u23 Z2819 23) 53),(R Z4578 u106 106)⟩,⟨⟨Z913,(R (R Z6026 u64 64) u128 128),Z913,Z913⟩,⟨Z2242,Z7167,Z2242,Z2242⟩,(R (R Z3104 u122 122) u128 128),(R Z5155 u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z5465 u91 91) u106 106),Z88,Z88⟩,⟨(R Z1282 u91 91),Z6422,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2455,(R Z7441 u80 80),Z2455,Z2455⟩,Z3647⟩,⟨⟨(R u68 Z361 68),(R (R Z5723 u39 39) u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z6716 u80 80),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2707,(R Z7692 u94 94),Z2707,Z2707⟩,(R Z4274 u106 106)⟩,⟨⟨(R u78 Z687 78),Z5814,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z2030,(R (R Z6981 u64 64) u128 128),Z2030,Z2030⟩,Z2897,Z4679⟩,⟨⟨(R u4 Z980 4),Z6118,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2278,(R Z7194 u80 80),Z2278,Z2278⟩,Z3255,(R (R Z5317 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5532 u39 39) u103 103) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1363 u25 25) u59 59),(R (R Z6492 u64 64) u128 128),(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R (R Z7473 u64 64) u80 80) u128 128),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3741⟩,⟨⟨(R u65 Z428 65),(R (R Z5741 u39 39) u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1736,(R (R Z6828 u64 64) u128 128),Z1736,Z1736⟩,⟨(R u117 Z2739 117),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,(R Z4362 u91 91)⟩,⟨⟨(R u15 Z715 15),Z5839,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u121 Z2126 121),Z7024,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2941 121),Z4728⟩,⟨⟨(R u68 Z1016 68),Z6184,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2323,(R Z7252 u94 94),Z2323,Z2323⟩,Z3357,(R (R Z5366 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5553,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1470 u25 25) u61 61),Z6582,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨(R Z2610 u122 122),(R Z7512 u94 94),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3826⟩,⟨⟨(R Z543 u91 91),(R Z5760 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u4 Z1827 4),Z6906,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2758 53),(R (R Z7814 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R Z4536 u39 39) u103 103)⟩,⟨⟨(R u65 Z840 65),Z5866,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2220,(R Z7076 u80 80),Z2220,Z2220⟩,(R u121 Z3027 121),Z5106⟩,⟨⟨Z1103,Z6286,Z1103,Z1103⟩,⟨(R u38 Z2356 38),(R (R Z7289 u64 64) u128 128),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3493,Z5395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5425 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1219 96),(R Z6362 u94 94),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u15 Z2420 15),(R (R Z7369 u64 64) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3594⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z5709 u39 39) u103 103) u106 106),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u15 Z1565 15),Z6678,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2680,(R (R Z7631 u64 64) u128 128),Z2680,Z2680⟩,Z4134⟩,⟨⟨Z599,(R Z5782 u106 106),Z599,Z599⟩,⟨(R u117 Z1914 117),(R (R Z6936 u80 80) u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2843 117),(R Z4588 u106 106)⟩,⟨⟨Z917,Z6038,Z917,Z917⟩,⟨Z2253,(R Z7173 u80 80),Z2253,Z2253⟩,(R u121 (R u117 Z3149 117) 121),Z5165⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5479 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1302,Z6434,Z1302,Z1302⟩,⟨Z2461,(R (R Z7447 u80 80) u94 94),Z2461,Z2461⟩,Z3691⟩,⟨⟨(R u68 Z373 68),(R (R Z5727 u39 39) u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z6740,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2714,(R (R Z7726 u64 64) u128 128),Z2714,Z2714⟩,Z4296⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z5821,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R Z2055 u39 39),(R Z6997 u94 94),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R Z2906 u128 128),Z4684⟩,⟨⟨(R u4 Z987 4),Z6134,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2290 u106 106),(R Z7199 u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3259 u128 128),(R Z5326 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5537 u39 39) u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1398,Z6514,Z1398,Z1398⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3763⟩,⟨⟨Z440,(R (R Z5745 u39 39) u103 103),Z440,Z440⟩,⟨(R (R Z1764 u102 102) u106 106),Z6860,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u117 Z2743 117),Z7789,(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z4382 u106 106)⟩,⟨⟨(R u15 Z719 15),Z5846,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z2149,Z7031,Z2149,Z2149⟩,(R (R u121 Z2945 121) u122 122),Z5080⟩,⟨⟨(R u117 Z1056 117),Z6214,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2336,Z7260,Z2336,Z2336⟩,Z3378,(R Z5373 u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5559,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1485,(R (R Z6626 u64 64) u128 128),Z1485,Z1485⟩,⟨(R (R Z2635 u49 49) u59 59),(R Z7522 u94 94),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,Z3831⟩,⟨⟨(R u4 Z548 4),(R Z5764 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1834 4),Z6910,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2762 53),(R (R Z7836 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R Z4544 u39 39) u103 103)⟩,⟨⟨Z859,Z5872,Z859,Z859⟩,⟨Z2225,Z7089,Z2225,Z2225⟩,(R u121 Z3039 121),Z5114⟩,⟨⟨Z1118,(R Z6298 u80 80),Z1118,Z1118⟩,⟨(R u38 Z2365 38),(R (R Z7297 u80 80) u94 94),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3539,Z5402⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22783 ok22783)
