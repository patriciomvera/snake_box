import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s24089 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 95663551791109) (lf 155653) (lf 155653)) (node (lf 3959808043) (lf 1135019264605519926) (lf 3959808043) (lf 3959808043)) (node (lf 1071971074081079438) (lf 14899314700) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 811091)) (node (node (lf 10403045515) (lf 1026932871938015237) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 1144031961552732246) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 104463537258516) (lf 122610110881943) (lf 122610110881943)) (lf 1148555360443678942)) (node (node (lf 5838675991) (lf 1080962874132037660) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 15234940950) (lf 68723570860085) (lf 68723570860085)) (node (lf 1013431976446263456) (lf 10335256602) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211577)) (node (node (lf 1288063580436119574) (lf 1026916379263418414) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 5436416069) (lf 1022435876628267088) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 999906881764360248) (lf 1958091) (lf 1958091)) (lf 3285391))) (node (node (node (lf 1597587) (lf 98964972716084) (lf 1597587) (lf 1597587)) (node (lf 15906250893) (lf 1080990361923141686) (lf 15906250893) (lf 15906250893)) (node (lf 16175079633) (lf 6493974567954688507918) (lf 16175079633) (lf 16175079633)) (lf 7852564533)) (node (node (lf 783705509597364358) (lf 1144031961552699397) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 9372026978707803340900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 7969714098252183502870) (lf 1777753) (lf 1777753)) (lf 3326217)) (node (node (lf 3825475609) (lf 1026922976333217820) (lf 3825475609) (lf 3825475609)) (node (lf 12819325103) (lf 1022413883174158368) (lf 12819325103) (lf 12819325103)) (node (lf 128108474179749) (lf 855771894291857440) (lf 128108474179749) (lf 128108474179749)) (lf 3227973)) (node (node (lf 12013854883) (lf 1080959575597465646) (lf 12013854883) (lf 12013854883)) (node (lf 6107537483) (lf 5903597691702104670220) (lf 6107537483) (lf 6107537483)) (node (lf 16980517101) (lf 120960775290940) (lf 16980517101) (lf 16980517101)) (lf 3441021))) (node (node (node (lf 1237127) (lf 126450682740741) (lf 1237127) (lf 1237127)) (node (lf 105015240155303) (lf 9298122885732774887482) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761491) (lf 114358739402766) (lf 1761491) (lf 1761491)) (lf 16577667257)) (node (node (lf 10805715085) (lf 1144039658134208517) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 138003474382860) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272217) (lf 990896381692985366) (lf 15101272217) (lf 15101272217)) (lf 3326231)) (node (node (lf 6107144219) (lf 1080981565829988380) (lf 6107144219) (lf 6107144219)) (node (lf 13624713411) (lf 1044959919126413348) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 101166076067876) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490135)) (node (node (lf 56628540203047) (lf 7527109350565335220276) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301381) (lf 693631312455745548) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194343) (lf 14899871824) (lf 16175194343) (lf 16175194343)) (lf 95666571690012))) (node (node (node (lf 1253521) (lf 1026922976333217797) (lf 1253521) (lf 1253521)) (node (lf 11216124826914795094032) (lf 9371981919621785370682) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 118761350267028) (lf 720657308266528788) (lf 118761350267028) (lf 118761350267028)) (lf 14020088513050675347516)) (node (node (lf 14161207443) (lf 963865983540641820) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1022405086275698708) (lf 1531963) (lf 1531963)) (node (lf 193520556769360) (lf 999887088541499418) (lf 193520556769360) (lf 193520556769360)) (lf 3408175)) (node (node (lf 18143888187405) (lf 1144039658134208540) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687883331) (lf 16845832248) (lf 56630687883331) (lf 56630687883331)) (node (lf 893003) (lf 8560118009296671146032) (lf 893003) (lf 893003)) (lf 3408225)) (node (node (lf 7046766629) (lf 1144013269855060020) (lf 7046766629) (lf 7046766629)) (node (lf 14027415695) (lf 828739301277106188) (lf 14027415695) (lf 14027415695)) (lf 132507192074449) (lf 138546786828293)))) (node (node (node (node (lf 286739) (lf 1080959577006932014) (lf 286739) (lf 286739)) (node (lf 1400995) (lf 1080981565829988406) (lf 1400995) (lf 1400995)) (node (lf 1712209) (lf 7010429358823966933006) (lf 1712209) (lf 1712209)) (lf 2023651)) (node (node (lf 13624369291) (lf 1080976069681348684) (lf 13624369291) (lf 13624369291)) (node (lf 12550840499) (lf 9372026971011221946454) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 114359142055956) (lf 122609976631495) (lf 122609976631495)) (lf 9408965512754617893054)) (node (node (lf 83573018345606) (lf 112155286749212) (lf 83573018345606) (lf 83573018345606)) (node (lf 1423205656064114716) (lf 124804905009178) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 843875) (lf 114359544709146) (lf 843875) (lf 843875)) (lf 3359035)) (node (node (lf 1318945) (lf 7527109347266800336942) (lf 1318945) (lf 1318945)) (node (lf 7047159881) (lf 15235416144) (lf 7047159881) (lf 7047159881)) (node (lf 2056395) (lf 999917876880801848) (lf 2056395) (lf 2056395)) (lf 3482023))) (node (node (node (lf 172037) (lf 1080962875541815348) (lf 172037) (lf 172037)) (node (lf 1062946280492531852) (lf 1144052852273938486) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 132506252353741) (lf 999887087736193038) (lf 132506252353741) (lf 132506252353741)) (lf 8523800631)) (node (node (lf 3288473615) (lf 126450683035653) (lf 3288473615) (lf 3288473615)) (node (lf 99517816152213) (lf 9372081028500401651824) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272279) (lf 90170020102166) (lf 15101272279) (lf 15101272279)) (lf 3293453)) (node (node (lf 10805780631) (lf 1144016568389681180) (lf 10805780631) (lf 10805780631)) (node (lf 139650796044462) (lf 1022425977802244128) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 104464342564896) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 55528894308389) (lf 9371972905825460846638) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758980291) (lf 78074720927756) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 1818684) (lf 15906676941) (lf 15906676941)) (lf 3359103))) (node (node (node (lf 598021) (lf 131950455947318) (lf 598021) (lf 598021)) (node (lf 131403519221903) (lf 1080966172667232314) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 14765113358) (lf 14430134419) (lf 14430134419)) (lf 16510550200)) (node (node (lf 14027071633) (lf 1144040757645852677) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730988573316399126) (lf 1022398488803180558) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696388194831515674) (lf 108861718052886) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3490079)) (node (node (lf 102264984453258) (lf 125351037190172) (lf 102264984453258) (lf 102264984453258)) (node (lf 1613893) (lf 1022425978204897318) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 6789194543922755797030) (lf 15638257893) (lf 15638257893)) (lf 3227993)) (node (node (lf 783718705347707014) (lf 8855274923874838855732) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121510062301325) (lf 720652910220017676) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 15571058792) (lf 17114718439) (lf 17114718439)) (lf 102258473926661))) (node (node (node (lf 1646745) (lf 1080966174210916410) (lf 1646745) (lf 1646745)) (node (lf 16174686383) (lf 963882476483821644) (lf 16174686383) (lf 16174686383)) (node (lf 48934106587207) (lf 90169885884436) (lf 48934106587207) (lf 48934106587207)) (lf 139105000063196)) (node (node (lf 1220629) (lf 1035923578652311580) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 1022435872601735188) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123710025212113) (lf 7010510430214329516058) (lf 123710025212113) (lf 123710025212113)) (lf 3260721)) (node (node (lf 10478020867438799962132) (lf 1135039055815114780) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14430052551) (lf 15235514428) (lf 14430052551) (lf 14430052551)) (node (lf 909355) (lf 104465416306736) (lf 909355) (lf 909355)) (lf 3375461)) (node (node (lf 11342766245) (lf 9371981916323250487348) (lf 11342766245) (lf 11342766245)) (node (lf 16040845521) (lf 855760899175579660) (lf 16040845521) (lf 16040845521)) (lf 132506789224625) (lf 139646903238684)))) (node (node (node (node (lf 1204357) (lf 1144009971319816197) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 131948912263222) (lf 12550791339) (lf 12550791339)) (node (lf 12396644407632368042000) (lf 999881590177972238) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2056403)) (node (node (lf 81000833945388945089052676) (lf 1144026464464650316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 1080990361923141722) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 1044957169273602068) (lf 135804653068439) (lf 135804653068439)) (lf 3416479)) (node (node (lf 1253401) (lf 125351036895260) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 1022435873004388378) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859747) (lf 14899429402) (lf 1859747) (lf 1859747)) (lf 3506491)) (node (node (lf 15100813457) (lf 8855274920576303972398) (lf 15100813457) (lf 15100813457)) (node (lf 15638012103) (lf 15235481688) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 127555697705016) (lf 1941613) (lf 1941613)) (lf 3506547))) (node (node (node (lf 1220741) (lf 1144013269854748677) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 8486421110491804434490) (lf 1433647) (lf 1433647)) (node (lf 132506252353681) (lf 7674638246268285353998) (lf 132506252353681) (lf 132506252353681)) (lf 2089207)) (node (node (lf 5435957261) (lf 138547391594586) (lf 5435957261) (lf 5435957261)) (node (lf 828761849185206420) (lf 1022405085738827788) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564384969) (lf 91269531746326) (lf 14564384969) (lf 14564384969)) (lf 3227925)) (node (node (lf 12416393365) (lf 1035940071326973980) (lf 12416393365) (lf 12416393365)) (node (lf 12416589985) (lf 138003608764448) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563297027211302) (lf 114359947362336) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342663)) (node (node (lf 125906229436579) (lf 9298239972726016966702) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 7010429357724455305228) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 14899724350) (lf 1941709) (lf 1941709)) (lf 3473791))) (node (node (node (lf 335897) (lf 139646432886789) (lf 335897) (lf 335897)) (node (lf 8781505959783715651750) (lf 8855446063959214129210) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832787653) (lf 675621311992741908) (lf 14832787653) (lf 14832787653)) (lf 1040507)) (node (node (lf 1543675923) (lf 1144046255673950320) (lf 1543675923) (lf 1543675923)) (node (lf 11511025036863824265240) (lf 1130491476929937422) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 138553499295948) (lf 122060555862038) (lf 138553499295948) (lf 138553499295948)) (lf 3277089)) (node (node (lf 102264984453258) (lf 139646433181724) (lf 102264984453258) (lf 102264984453258)) (node (lf 15369543875) (lf 15235072038) (lf 15369543875) (lf 15369543875)) (node (lf 16175145189) (lf 8560118003799113007142) (lf 16175145189) (lf 16175145189)) (lf 3359067)) (node (node (lf 1035923583015338118) (lf 9298077846437966217268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 999887087601975308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114718383) (lf 117653515763717))) (node (node (node (lf 1006739467) (lf 1144016568389681157) (lf 1006739467) (lf 1006739467)) (node (lf 16174686383) (lf 1080976068271882316) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419557713788950) (lf 999895884231999508) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2089087)) (node (node (lf 10182836929063844724740) (lf 98959670804508) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015911276699) (lf 1130488178931875862) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025113761) (lf 828746997858500634) (lf 123710025113761) (lf 123710025113761)) (lf 3473717)) (node (node (lf 4228128795) (lf 6862999539014284247086) (lf 4228128795) (lf 4228128795)) (node (lf 127008023044291) (lf 1022431477373730878) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133264657432618) (lf 999917876343930928) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539301)) (node (node (lf 11879653541) (lf 918836583665713206) (lf 11879653541) (lf 11879653541)) (node (lf 13624729743) (lf 999903580276637708) (lf 13624729743) (lf 13624729743)) (lf 1085498367919390896) (lf 95666437537838)))) (node (node (node (node (lf 1204363) (lf 918833285130780677) (lf 1204363) (lf 1204363)) (node (lf 11879669901) (lf 1080987063388209206) (lf 11879669901) (lf 11879669901)) (node (lf 16174948557) (lf 990876589946519566) (lf 16174948557) (lf 16174948557)) (lf 1728691)) (node (node (lf 918813498284261508) (lf 1080981565829988357) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538930286629) (lf 1144052852273938522) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571222) (lf 990876590483390486) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211529)) (node (node (lf 5972893719) (lf 918836583665713180) (lf 5972893719) (lf 5972893719)) (node (lf 4228309039) (lf 138003608715290) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076773038304280612) (lf 7674638256163890004000) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309885)) (node (node (lf 11208532131) (lf 8855401021365870575662) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 2056412) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 120959567183932) (lf 8389501029) (lf 8389501029)) (lf 3219847))) (node (node (node (lf 188423) (lf 112155286749189) (lf 188423) (lf 188423)) (node (lf 34637770711055) (lf 963872580879171642) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839151171) (lf 999903580410855438) (lf 5839151171) (lf 5839151171)) (lf 17114783959)) (node (node (lf 9731956877) (lf 1035953265466703877) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930791) (lf 124803965485068) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272217) (lf 120956345876502) (lf 15101272217) (lf 15101272217)) (lf 3162391)) (node (node (lf 14564139161) (lf 117653784674332) (lf 14564139161) (lf 14564139161)) (node (lf 104465954111648) (lf 1022408385884373028) (lf 104465954111648) (lf 104465954111648)) (node (lf 9076870068535266394310) (lf 1044957170078908448) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244369)) (node (node (lf 8412526037914533249156) (lf 98962086740020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124496039062568972) (lf 990874390789013516) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584210991) (lf 114362497499206) (lf 7584210991) (lf 7584210991)) (lf 138547525812229))) (node (node (node (lf 1187975) (lf 963872583899070522) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 8855464078357723643962) (lf 1450033) (lf 1450033)) (node (lf 14564237461) (lf 6789095454835348815892) (lf 14564237461) (lf 14564237461)) (lf 2089211)) (node (node (lf 12013707411) (lf 810743593928343580) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 138003608616974) (lf 12416622745) (lf 12416622745)) (node (lf 17114587351) (lf 720660606801412122) (lf 17114587351) (lf 17114587351)) (lf 3260709)) (node (node (lf 33537319477275) (lf 1135030259721961500) (lf 33537319477275) (lf 33537319477275)) (node (lf 15369609413) (lf 15235153968) (lf 15369609413) (lf 15369609413)) (node (lf 16175145129) (lf 114360350015526) (lf 16175145129) (lf 16175145129)) (lf 3490139)) (node (node (lf 3825541159) (lf 9371909858729212428340) (lf 3825541159) (lf 3825541159)) (node (lf 8707854107422429315212) (lf 7010510422517748121612) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13577312605488510992464) (lf 123154362794012))) (node (node (node (lf 9597722763) (lf 963882476215304197) (lf 9597722763) (lf 9597722763)) (node (lf 1974449) (lf 9372026965513663807564) (lf 1974449) (lf 1974449)) (node (lf 119311441748167) (lf 855765297222090772) (lf 119311441748167) (lf 119311441748167)) (lf 1720444884832075838)) (node (node (lf 12147957909) (lf 98962086723612) (lf 12147957909) (lf 12147957909)) (node (lf 1126004372998013082) (lf 124804636573718) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709622460577) (lf 936833390257602586) (lf 123709622460577) (lf 123709622460577)) (lf 3424567)) (node (node (lf 1812127759) (lf 8486313017503677579310) (lf 1812127759) (lf 1812127759)) (node (lf 4899528773) (lf 15235317828) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 127555160834096) (lf 1941707) (lf 1941707)) (lf 3457383)) (node (node (lf 15637815465) (lf 963882476215304246) (lf 15637815465) (lf 15637815465)) (node (lf 16040648847) (lf 990910674673270796) (lf 16040648847) (lf 16040648847)) (lf 958547) (lf 918829986595848197))))) (node (node (node (node (node (lf 548869) (lf 95666437832750) (lf 548869) (lf 548869)) (node (lf 3154468875) (lf 1144026463994478646) (lf 3154468875) (lf 3154468875)) (node (lf 1071978771065159822) (lf 5534689832924518449166) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 679987)) (node (node (lf 11476787339) (lf 1026932874152804428) (lf 11476787339) (lf 11476787339)) (node (lf 3691421747) (lf 8486529212276024311894) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 107762072190996) (lf 135804250415303) (lf 135804250415303)) (lf 1148555360443678910)) (node (node (lf 5838659603) (lf 1135006070465789980) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860061) (lf 16845553686) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013430876934635680) (lf 999903581216161818) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3227961)) (node (node (lf 1288063580436119566) (lf 1080959575597170734) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 5973286981) (lf 124809335406672) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 999907981276004408) (lf 1958059) (lf 1958059)) (lf 3375473))) (node (node (node (lf 1597603) (lf 1026919677798285317) (lf 1597603) (lf 1597603)) (node (lf 15906152589) (lf 1135033558256894006) (lf 15906152589) (lf 15906152589)) (node (lf 15101206673) (lf 720654009731645454) (lf 15101206673) (lf 15101206673)) (lf 2023543)) (node (node (lf 1187857) (lf 123154228576346) (lf 1187857) (lf 1187857)) (node (lf 93091568007182266614972436) (lf 9298240003512342544486) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12691792317210438467608) (lf 990879889018322966) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3195149)) (node (node (lf 5972959257) (lf 1035930175722176540) (lf 5972959257) (lf 5972959257)) (node (lf 17114325179) (lf 124805307662368) (lf 17114325179) (lf 17114325179)) (node (lf 1062977070778040516) (lf 972865486348320800) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3293509)) (node (node (lf 8338730055520019054755) (lf 1135002771931217966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107521091) (lf 6124958620587021942796) (lf 6107521091) (lf 6107521091)) (node (lf 16175177933) (lf 14496235580) (lf 16175177933) (lf 16175177933)) (lf 3473789))) (node (node (node (lf 1368199) (lf 131948911968261) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 9371909862027747311674) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728707) (lf 999917874062229518) (lf 1728707) (lf 1728707)) (lf 15638143161)) (node (node (lf 11879456909) (lf 1080990361923141637) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855654) (lf 124809469067276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558312547387064394) (lf 999903580947726358) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3490077)) (node (node (lf 50031738724379) (lf 1135024762163740700) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 15235055652) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 11006345252) (lf 1908841) (lf 1908841)) (lf 3539287)) (node (node (lf 88858040197222780681601030) (lf 837768492777685044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323589) (lf 7969687071156861091852) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114734831) (lf 127557308317776) (lf 17114734831) (lf 17114734831)) (lf 98964972404764))) (node (node (node (lf 1384593) (lf 1026922978548154426) (lf 1384593) (lf 1384593)) (node (lf 1369155862660448272) (lf 9298239979323086733370) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 120960373522580) (lf 7010483405318030360596) (lf 120960373522580) (lf 120960373522580)) (lf 1711436586065756220)) (node (node (lf 12013756563) (lf 95663551791132) (lf 12013756563) (lf 12013756563)) (node (lf 34638710399003) (lf 1022408384810631188) (lf 34638710399003) (lf 34638710399003)) (node (lf 193520556769312) (lf 87971265249306) (lf 193520556769312) (lf 193520556769312)) (lf 3440943)) (node (node (lf 33537319477269) (lf 1080990361923141660) (lf 33537319477269) (lf 33537319477269)) (node (lf 12027664485213765386246) (lf 124807857881148) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 892971) (lf 101166881374256) (lf 892971) (lf 892971)) (lf 3473761)) (node (node (lf 3825606697) (lf 8855446060660679245876) (lf 3825606697) (lf 3825606697)) (node (lf 14966988999) (lf 990893082486964236) (lf 14966988999) (lf 14966988999)) (lf 132507191877809) (lf 138546786828295)))) (node (node (node (node (lf 548883) (lf 1135002771930857477) (lf 548883) (lf 548883)) (node (lf 1532075) (lf 1135024762163740726) (lf 1532075) (lf 1532075)) (node (lf 62128917192781) (lf 81373390077966) (lf 62128917192781) (lf 62128917192781)) (lf 2023635)) (node (node (lf 7453250302387237781643) (lf 1135019264605519877) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170915) (lf 9372081014206750490710) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 118757188632596) (lf 118211661586583) (lf 118211661586583)) (lf 3162371)) (node (node (lf 963853893275631750) (lf 117653515976732) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564735) (lf 137999044542490) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 118757591285786) (lf 1876195) (lf 1876195)) (lf 3391803)) (node (node (lf 6509830173) (lf 7896044228741662457902) (lf 6509830173) (lf 6509830173)) (node (lf 13490512069) (lf 124809335472216) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 118759604551736) (lf 2056363) (lf 2056363)) (lf 3359091))) (node (node (node (lf 303109) (lf 1080962875676033076) (lf 303109) (lf 303109)) (node (lf 129754184630412) (lf 7896125300132025040954) (lf 129754184630412) (lf 129754184630412)) (node (lf 123709085556881) (lf 87970459942926) (lf 123709085556881) (lf 123709085556881)) (lf 7986798679)) (node (node (lf 5435957263) (lf 131948912263173) (lf 5435957263) (lf 5435957263)) (node (lf 101716973625493) (lf 1022395190134030348) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777879) (lf 747680005542428694) (lf 1777879) (lf 1777879)) (lf 3326221)) (node (node (lf 12416393367) (lf 963882476215304220) (lf 12416393367) (lf 12416393367)) (node (lf 12819308721) (lf 1022431475360464928) (lf 12819308721) (lf 12819308721)) (node (lf 57731273252903) (lf 107762877497376) (lf 57731273252903) (lf 57731273252903)) (lf 3227975)) (node (node (lf 10773132748219717271556) (lf 8855473078959908634670) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13758980235) (lf 5682263784414951669772) (lf 13758980235) (lf 13758980235)) (node (lf 1941733) (lf 15570108476) (lf 1941733) (lf 1941733)) (lf 3383707))) (node (node (node (lf 204817) (lf 138546787041285) (lf 204817) (lf 204817)) (node (lf 105015105904783) (lf 1135009369000984634) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832836819) (lf 14899331086) (lf 14832836819) (lf 14832836819)) (lf 135255501242552)) (node (node (lf 14027202705) (lf 1135039055815114757) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 1130485979371716622) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 114359276273686) (lf 15101305037) (lf 15101305037)) (lf 3522847)) (node (node (lf 10403070090) (lf 126450683035676) (lf 10403070090) (lf 10403070090)) (node (lf 11953832472922519257092) (lf 1022431475763118118) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175145191) (lf 999895885439959078) (lf 16175145191) (lf 16175145191)) (lf 3277145)) (node (node (lf 8486285992611741450374) (lf 9371783757939645825076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323533) (lf 7010483400919983849484) (lf 130306155323533) (lf 130306155323533)) (lf 1958119) (lf 102258473926663))) (node (node (node (lf 1646761) (lf 1135009369000722437) (lf 1646761) (lf 1646761)) (node (lf 11879702697) (lf 8855401037858544992332) (lf 11879702697) (lf 11879702697)) (node (lf 48934106488855) (lf 7010510426915794632724) (lf 48934106488855) (lf 48934106488855)) (lf 16980590828)) (node (node (lf 29139004497941) (lf 1080959575597105180) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178115550791936065562) (lf 124809334915092) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025212065) (lf 792718200839471130) (lf 123710025212065) (lf 123710025212065)) (lf 3309873)) (node (node (lf 10478020867438799962124) (lf 1144046255204073500) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15503794375) (lf 16846127164) (lf 15503794375) (lf 15503794375)) (node (lf 811083) (lf 107763951239216) (lf 811083) (lf 811083)) (lf 3391845)) (node (node (lf 11879653543) (lf 9298239976024551850036) (lf 11879653543) (lf 11879653543)) (node (lf 14966988943) (lf 972854491232043020) (lf 14966988943) (lf 14966988943)) (lf 1085498367919587536) (lf 139646432673799)))) (node (node (node (node (lf 1138823) (lf 1144009971790233646) (lf 1138823) (lf 1138823)) (node (lf 12550758563) (lf 138546787336246) (lf 12550758563) (lf 12550758563)) (node (lf 12396716465226405969936) (lf 82472901722126) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2056371)) (node (node (lf 9887797112474236461060) (lf 117653784674309) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 837768498751226002) (lf 1135033558256894042) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804116066455) (lf 14899380244) (lf 135804116066455) (lf 135804116066455)) (lf 3514795)) (node (node (lf 1677910037) (lf 131948911968284) (lf 1677910037) (lf 1677910037)) (node (lf 4228341807) (lf 124809334964250) (lf 4228341807) (lf 4228341807)) (node (lf 64328477483077) (lf 127553684439066) (lf 64328477483077) (lf 64328477483077)) (lf 3522875)) (node (node (lf 123156108083344) (lf 9297996778346138517550) (lf 123156108083344) (lf 123156108083344)) (node (lf 14027399365) (lf 16846094424) (lf 14027399365) (lf 14027399365)) (node (lf 7584194661) (lf 122058541875260) (lf 7584194661) (lf 7584194661)) (lf 3252619))) (node (node (node (lf 1351813) (lf 1144013270325116980) (lf 1351813) (lf 1351813)) (node (lf 34637904994343) (lf 8855355991966666555450) (lf 34637904994343) (lf 34637904994343)) (node (lf 8855446076609772716176) (lf 96766553096206) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2023655)) (node (node (lf 3288604689) (lf 139646433181701) (lf 3288604689) (lf 3288604689)) (node (lf 99517749035156) (lf 1022407284762116108) (lf 99517749035156) (lf 99517749035156)) (node (lf 14564384921) (lf 96767089967126) (lf 14564384921) (lf 14564384921)) (lf 3277077)) (node (node (lf 14563877013) (lf 1080976068271767580) (lf 14563877013) (lf 14563877013)) (node (lf 12752191664) (lf 1044959918857977888) (lf 12752191664) (lf 12752191664)) (node (lf 131407277777063) (lf 118757993938976) (lf 131407277777063) (lf 131407277777063)) (lf 3375437)) (node (node (lf 12148088997) (lf 9372026949020989390894) (lf 12148088997) (lf 12148088997)) (node (lf 44535388872717) (lf 81373255860236) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 127556100358206) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 598057) (lf 918836587491065914) (lf 598057) (lf 598057)) (node (lf 8781442908838841073806) (lf 9298167921729048674362) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832787605) (lf 7010438369321756573716) (lf 14832787605) (lf 14832787605)) (lf 1007707)) (node (node (lf 1812111379) (lf 1144046255204073479) (lf 1812111379) (lf 1812111379)) (node (lf 1405154423445192728) (lf 1022413881966198798) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15101321431) (lf 14765178902) (lf 15101321431) (lf 15101321431)) (lf 3178789)) (node (node (lf 102264984453258) (lf 1026943867054456860) (lf 102264984453258) (lf 102264984453258)) (node (lf 13758963909) (lf 16845684774) (lf 13758963909) (lf 13758963909)) (node (lf 15638241481) (lf 101166210285606) (lf 15638241481) (lf 15638241481)) (lf 3391835)) (node (node (lf 1384489) (lf 9371864822732938641460) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 87970325725196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1958063) (lf 117653515763719))) (node (node (node (lf 1812045835) (lf 1144016568860000314) (lf 1812045835) (lf 1812045835)) (node (lf 132503030849681) (lf 1144026463994593356) (lf 132503030849681) (lf 132503030849681)) (node (lf 12618104419557713690646) (lf 96766955749396) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 1720444884832141422)) (node (node (lf 10182836931263069331460) (lf 837768490630152220) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 105015911211163) (lf 1022405086409916438) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890961617) (lf 990893083426488346) (lf 123709890961617) (lf 123709890961617)) (lf 3522869)) (node (node (lf 2214780943) (lf 7527082325669036064814) (lf 2214780943) (lf 2214780943)) (node (lf 15503909063) (lf 124809469476926) (lf 15503909063) (lf 15503909063)) (node (lf 1958125) (lf 118759067680816) (lf 1958125) (lf 1958125)) (lf 3359079)) (node (node (lf 12416524453) (lf 1026922976333217846) (lf 12416524453) (lf 12416524453)) (node (lf 14966939791) (lf 104463000387596) (lf 14966939791) (lf 14966939791)) (lf 1085498367650955440) (lf 95666571755566)))) (node (node (node (node (lf 1335435) (lf 918833288956182580) (lf 1335435) (lf 1335435)) (node (lf 11476967565) (lf 1080989262411497526) (lf 11476967565) (lf 11476967565)) (node (lf 14027432081) (lf 999883789201260558) (lf 14027432081) (lf 14027432081)) (lf 1126035161941164210)) (node (node (lf 1171471) (lf 1080981567239487574) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 9298240000213807661152) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076770979996205891734) (lf 999883789738131478) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227913)) (node (node (lf 2214797333) (lf 963872580610506780) (lf 2214797333) (lf 2214797333)) (node (lf 69823216672815) (lf 16845586458) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598382910851810972958756) (lf 999895885037305888) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3350935)) (node (node (lf 11476967587) (lf 9298122879135705120814) (lf 11476967587) (lf 11476967587)) (node (lf 15638077641) (lf 1859806) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 13288128572) (lf 7315693645) (lf 7315693645)) (lf 3375485))) (node (node (node (lf 319495) (lf 117656670355510) (lf 319495) (lf 319495)) (node (lf 91277957943850287122169894) (lf 8265105217603160948794) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839151123) (lf 104463134605326) (lf 5839151123) (lf 5839151123)) (lf 16577781975)) (node (node (lf 10805715087) (lf 1080989263820882020) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930775) (lf 1022431474018287628) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777865) (lf 122055857504278) (lf 1777865) (lf 1777865)) (lf 3211543)) (node (node (lf 7969822190145161576596) (lf 1008923970718318620) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12349472928) (lf 124805576097828) (lf 12349472928) (lf 12349472928)) (node (lf 9076870068535266394278) (lf 14899478560) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408215)) (node (node (lf 1368103) (lf 1026919677798301748) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 999881590043754508) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 14899789894) (lf 8523735143) (lf 8523735143)) (lf 139647037456389))) (node (node (node (lf 1253511) (lf 102263507599418) (lf 1253511) (lf 1253511)) (node (lf 62125695688745) (lf 9371972912422530613306) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832672917) (lf 693635710502256660) (lf 14832672917) (lf 14832672917)) (lf 2056379)) (node (node (lf 14161191059) (lf 95661135872028) (lf 14161191059) (lf 14161191059)) (node (lf 1515701) (lf 15234875406) (lf 1515701) (lf 1515701)) (node (lf 139653010940118) (lf 7010483408616565243930) (lf 139653010940118) (lf 139653010940118)) (lf 3309861)) (node (node (lf 15944730714125) (lf 1144037459110920220) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 16845766704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855486620552901755048) (lf 999917875672842278) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539291)) (node (node (lf 7046766631) (lf 1026919677798596660) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898083468) (lf 91268860657676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13577312605488510992432) (lf 125353251864604))) (node (node (node (lf 10403029131) (lf 963882479369502796) (lf 10403029131) (lf 10403029131)) (node (lf 16174686353) (lf 9372081008709192351820) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748119) (lf 120956211658772) (lf 119311441748119) (lf 119311441748119)) (lf 14093884496544902529086)) (node (node (lf 810731505810817156) (lf 1008905279020367900) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126002723126591642) (lf 1022431474689376278) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1013431976714764496) (lf 972862187813437466) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473719)) (node (node (lf 4228079639) (lf 9297969756748374245422) (lf 4228079639) (lf 4228079639)) (node (lf 5436416071) (lf 1022431477910601798) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 120958627577912) (lf 1941675) (lf 1941675)) (lf 3539303)) (node (node (lf 15637881001) (lf 112156226453558) (lf 15637881001) (lf 15637881001)) (node (lf 16040845455) (lf 118756651761676) (lf 16040845455) (lf 16040845455)) (lf 958515) (lf 918829990421299246))))) (node (node (node (node (node (lf 155659) (lf 1026916379263352837) (lf 155659) (lf 155659)) (node (lf 3959775243) (lf 117653784674358) (lf 3959775243) (lf 3959775243)) (node (lf 1071978771065127054) (lf 5903624714399380570126) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 111830139851395718072385586)) (node (node (lf 13624270987) (lf 1035940071326973957) (lf 13624270987) (lf 13624270987)) (node (lf 3959857203) (lf 9371981935014948159574) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 108861583835156) (lf 119311441649815) (lf 119311441649815)) (lf 1148555360443547838)) (node (node (lf 5838921751) (lf 1144013269854748700) (lf 5838921751) (lf 5838921751)) (node (lf 68723570810909) (lf 1022405086678351898) (lf 68723570810909) (lf 68723570810909)) (node (lf 1859683) (lf 104463939911706) (lf 1859683) (lf 1859683)) (lf 3277113)) (node (node (lf 1288063580436086798) (lf 1135002771930923054) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 5973352521) (lf 124809469624400) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 999913478834225208) (lf 1859787) (lf 1859787)) (lf 3408241))) (node (node (node (lf 7158066364012550996100) (lf 1026919680013271092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96768433094796) (lf 1135039055815114806) (lf 96768433094796) (lf 96768433094796)) (node (lf 16174948497) (lf 7674566188674247294990) (lf 16174948497) (lf 16174948497)) (lf 8523800679)) (node (node (lf 1140973581) (lf 125351037190149) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740197) (lf 9372026979807314968678) (lf 101716973740197) (lf 101716973740197)) (node (lf 1549287205854838808) (lf 999887088273063958) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3244301)) (node (node (lf 5973155865) (lf 1080966172666970140) (lf 5973155865) (lf 5973155865)) (node (lf 17114325167) (lf 1022421579755667488) (lf 17114325167) (lf 17114325167)) (node (lf 1062977070778040484) (lf 10737909792) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3342661)) (node (node (lf 1351717) (lf 1144009971320176686) (lf 1351717) (lf 1351717)) (node (lf 6107521035) (lf 7010402336126691033100) (lf 6107521035) (lf 6107521035)) (node (lf 1974509) (lf 1802300) (lf 1974509) (lf 1974509)) (lf 3506557))) (node (node (node (lf 1630343) (lf 131950321729590) (lf 1630343) (lf 1630343)) (node (lf 131403519221927) (lf 1008908577555562554) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728659) (lf 118756785979406) (lf 1728659) (lf 1728659)) (lf 16510681304)) (node (node (lf 14026940557) (lf 1135033558256893957) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855638) (lf 1044959917515800588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558312547387064346) (lf 104463671476246) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3359007)) (node (node (lf 3959644171) (lf 1144031961552699420) (lf 3959644171) (lf 3959644171)) (node (lf 14161600707) (lf 1022413883576811558) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 104464611000356) (lf 62129454243941) (lf 62129454243941)) (lf 3178841)) (node (node (lf 88859811084653856798556166) (lf 8264979113515059462196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 999883789067042828) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974511) (lf 14899937368) (lf 1974511) (lf 1974511)) (lf 98965106622492))) (node (node (node (lf 1646737) (lf 1026922978682372154) (lf 1646737) (lf 1646737)) (node (lf 1450159) (lf 9372026955618059157562) (lf 1450159) (lf 1450159)) (node (lf 120960776175764) (lf 7969714097152671875092) (lf 120960776175764) (lf 120960776175764)) (lf 1711436586065690684)) (node (node (lf 14161240211) (lf 1008901980485435420) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 124804502355988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193520556703776) (lf 90170288537626) (lf 193520556703776) (lf 193520556703776)) (lf 3457327)) (node (node (lf 33537319477261) (lf 1135033558256893980) (lf 33537319477261) (lf 33537319477261)) (node (lf 98531217821732469624815622) (lf 124808529051708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 122057602334768) (lf 909411) (lf 909411)) (lf 3490145)) (node (node (lf 7046832169) (lf 9298167918430513791028) (lf 7046832169) (lf 7046832169)) (node (lf 16040730823) (lf 999900281741705228) (lf 16040730823) (lf 16040730823)) (lf 132507057856721) (lf 138547525812252)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135002772535476270) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400971) (lf 1144031961552699446) (lf 1400971) (lf 1400971)) (node (lf 62128917192777) (lf 675618013457858574) (lf 62128917192777) (lf 62128917192777)) (lf 2023603)) (node (node (lf 1155085) (lf 1135019265209892940) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 1080987063388209242) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 122060555845652) (lf 135804653068487) (lf 135804653068487)) (lf 3227907)) (node (node (lf 117657945956486) (lf 6040240156) (lf 117657945956486) (lf 117657945956486)) (node (lf 34638576148527) (lf 1022425977399590938) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892579) (lf 122060555894810) (lf 1892579) (lf 1892579)) (lf 3440955)) (node (node (lf 10625756950164750401552) (lf 837765194242801710) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14027399367) (lf 124809469689944) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 14765457464) (lf 1663147) (lf 1663147)) (lf 3391859))) (node (node (node (lf 565253) (lf 1135006070465789957) (lf 565253) (lf 565253)) (node (lf 129753781928076) (lf 918836584605384762) (lf 129753781928076) (lf 129753781928076)) (node (lf 132505178579089) (lf 90169483231246) (lf 132505178579089) (lf 132505178579089)) (lf 7986798647)) (node (node (lf 2214731789) (lf 131950321729626) (lf 2214731789) (lf 2214731789)) (node (lf 101167217918116) (lf 1022398488668962828) (lf 101167217918116) (lf 101167217918116)) (node (lf 123709622509769) (lf 7305658333195195957270) (lf 123709622509769) (lf 123709622509769)) (lf 3178773)) (node (node (lf 14563877015) (lf 112156226453532) (lf 14563877015) (lf 14563877015)) (node (lf 12819308705) (lf 1022435873407041568) (lf 12819308705) (lf 12819308705)) (node (lf 108203214782563847118798918) (lf 108862389141536) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260743)) (node (node (lf 12148056227) (lf 9298194936729743179822) (lf 12148056227) (lf 12148056227)) (node (lf 1663171) (lf 6789068428839538032652) (lf 1663171) (lf 1663171)) (node (lf 16980484301) (lf 114361960628286) (lf 16980484301) (lf 16980484301)) (lf 3408255))) (node (node (node (lf 335889) (lf 138547391594550) (lf 335889) (lf 335889)) (node (lf 105015105872015) (lf 1144016568389943354) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564352197) (lf 127552879132686) (lf 14564352197) (lf 14564352197)) (lf 15571026104)) (node (node (lf 7674638256168252850316) (lf 1135039056419192944) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339772813353) (lf 1130488178395004942) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980386013) (lf 999917874599100438) (lf 16980386013) (lf 16980386013)) (lf 3211553)) (node (node (lf 12483518610) (lf 131948912263196) (lf 12483518610) (lf 12483518610)) (node (lf 97926681079912863791333380) (lf 1022435873809694758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257865) (lf 8560081975002093977638) (lf 15638257865) (lf 15638257865)) (lf 3293529)) (node (node (lf 1035920284480454790) (lf 7896125296833490157620) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793800333) (lf 7674566187574735667212) (lf 121509793800333) (lf 121509793800333)) (lf 16040911023) (lf 102263641554972))) (node (node (node (lf 7379454317793767374980) (lf 1135009369605242938) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030849705) (lf 9298122895628379537484) (lf 132503030849705) (lf 132503030849705)) (node (lf 47834326425623) (lf 91269397528596) (lf 47834326425623) (lf 47834326425623)) (lf 139105000063196)) (node (node (lf 83417800140907063963435012) (lf 1135002771930857500) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124557991190806554) (lf 1044959918052671508) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025179345) (lf 7010555466210603302938) (lf 123710025179345) (lf 123710025179345)) (lf 3375413)) (node (node (lf 2214813719) (lf 1144052852273938460) (lf 2214813719) (lf 2214813719)) (node (lf 14430036163) (lf 127558583386172) (lf 14430036163) (lf 14430036163)) (node (lf 811051) (lf 108863462883376) (lf 811051) (lf 811051)) (lf 3424613)) (node (node (lf 12416524455) (lf 9372026952319524274228) (lf 12416524455) (lf 12416524455)) (node (lf 16040730767) (lf 120955674787852) (lf 16040730767) (lf 16040730767)) (lf 1085498367919587504) (lf 810743599364210734)))) (node (node (node (node (lf 1204359) (lf 98964972421172) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 139646433181750) (lf 12550758539) (lf 12550758539)) (node (lf 101553901350691461164236816) (lf 6125012664882062114830) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1859795)) (node (node (lf 13758472331) (lf 1008923973201428566) (lf 13758472331) (lf 13758472331)) (node (lf 1482805) (lf 1135039055815114842) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 127553281785876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3383707)) (node (node (lf 2214797335) (lf 138546787041308) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705583) (lf 138003474497562) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 90170691190816) (lf 57731139018789) (lf 57731139018789)) (lf 3244349)) (node (node (lf 1335331) (lf 9371783754641110941742) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 15235530972) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 12751192124) (lf 8389533805) (lf 8389533805)) (lf 3449251))) (node (node (node (lf 1613957) (lf 102263507337270) (lf 1613957) (lf 1613957)) (node (lf 26941189316623) (lf 9298077849736501100602) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 101164599672846) (lf 1728595) (lf 1728595)) (lf 2023639)) (node (node (lf 5436088337) (lf 139646903238746) (lf 5436088337) (lf 5436088337)) (node (lf 101167217803412) (lf 1022408384273760268) (lf 101167217803412) (lf 101167217803412)) (node (lf 15101272265) (lf 999900282412793878) (lf 15101272265) (lf 15101272265)) (lf 3293461)) (node (node (lf 12416458905) (lf 1135019264605519900) (lf 12416458905) (lf 12416458905)) (node (lf 12752191648) (lf 15235022880) (lf 12752191648) (lf 12752191648)) (node (lf 128108608413863) (lf 122060555943968) (lf 128108608413863) (lf 128108608413863)) (lf 3440973)) (node (node (lf 15369314469) (lf 9372080992216517935150) (lf 15369314469) (lf 15369314469)) (node (lf 12249124497688531386436) (lf 5903633720499123699724) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211047) (lf 14765555780) (lf 7584211047) (lf 7584211047)) (lf 3539327))) (node (node (node (lf 79791760605869320014184452) (lf 918836587625283642) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651726) (lf 9371954898024021098554) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832836805) (lf 7969669061156398088212) (lf 14832836805) (lf 14832836805)) (lf 1007675)) (node (node (lf 10134659219) (lf 1144052852273938437) (lf 10134659219) (lf 10134659219)) (node (lf 1405154423310975000) (lf 1022431474152505358) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 140202833862871) (lf 14899396630) (lf 140202833862871) (lf 140202833862871)) (lf 3195173)) (node (node (lf 18143888236565) (lf 1035951066443415580) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840344261) (lf 1022431476434206768) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241449) (lf 11140562982) (lf 15638241449) (lf 15638241449)) (lf 3440987)) (node (node (lf 2751782949) (lf 963869282344288308) (lf 2751782949) (lf 2751782949)) (node (lf 8707800064226900869260) (lf 738667308729532428) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1974385) (lf 6040027141))) (node (node (node (lf 2885787659) (lf 1144016568389681159) (lf 2885787659) (lf 2885787659)) (node (lf 1450153) (lf 8855473095452583051340) (lf 1450153) (lf 1450153)) (node (lf 12618104419007622332438) (lf 828743699323617300) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 14093884496544902529086)) (node (node (lf 10268876947) (lf 918833285130780700) (lf 10268876947) (lf 10268876947)) (node (lf 1126004372998078634) (lf 1130491477466808342) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709890961569) (lf 101165404979226) (lf 123709890961569) (lf 123709890961569)) (lf 3359031)) (node (node (lf 4228128791) (lf 810743596478529582) (lf 4228128791) (lf 4228128791)) (node (lf 8486466154191170060422) (lf 138003609010238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941731) (lf 14765391920) (lf 1941731) (lf 1941731)) (lf 3408231)) (node (node (lf 15637749925) (lf 1080966172666970166) (lf 15637749925) (lf 15637749925)) (node (lf 16040845511) (lf 990900779068473356) (lf 16040845511) (lf 16040845511)) (lf 1085497268139327664) (lf 837765197128482862)))) (node (node (node (node (lf 1597579) (lf 963869285229969460) (lf 1597579) (lf 1597579)) (node (lf 11879620749) (lf 1135032458745249846) (lf 11879620749) (lf 11879620749)) (node (lf 15101206729) (lf 84671925010446) (lf 15101206729) (lf 15101206729)) (lf 8389566565)) (node (node (lf 3154255887) (lf 1135024762163740677) (lf 3154255887) (lf 3154255887)) (node (lf 31339638464533) (lf 9372026976508780085344) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 84672461881366) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260681)) (node (node (lf 3825410069) (lf 102260621656092) (lf 3825410069) (lf 3825410069)) (node (lf 8523341879) (lf 1022407286104293408) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076771388835266596) (lf 96767761055776) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3547567)) (node (node (lf 12013838499) (lf 9371909855430677545006) (lf 12013838499) (lf 12013838499)) (node (lf 15638143177) (lf 2056414) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 122059749982268) (lf 8389501005) (lf 8389501005)) (lf 3391869))) (node (node (node (lf 581639) (lf 6040240133) (lf 581639) (lf 581639)) (node (lf 91277957943850287122137102) (lf 8486466146488078221370) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107586627) (lf 107761669537806) (lf 6107586627) (lf 6107586627)) (lf 16577798361)) (node (node (lf 11879456911) (lf 1135032458745249797) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 1022435872064864268) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777817) (lf 10066821142) (lf 1777817) (lf 1777817)) (lf 3227927)) (node (node (lf 1269787) (lf 1026938369496236060) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1022431475628900388) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 127554087092256) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424599)) (node (node (lf 30239724216359) (lf 1080962874132054068) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082829) (lf 82472767504396) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 127556637229126) (lf 7449927727) (lf 7449927727)) (lf 95660598853637))) (node (node (node (lf 1384583) (lf 102263641817146) (lf 1384583) (lf 1384583)) (node (lf 62125695688721) (lf 8855473085556978401338) (lf 62125695688721) (lf 62125695688721)) (node (lf 120960776290500) (lf 999883789603913748) (lf 120960776290500) (lf 120960776290500)) (lf 2072701)) (node (node (lf 10403111059) (lf 837765192095219740) (lf 10403111059) (lf 10403111059)) (node (lf 1515689) (lf 16845488142) (lf 1515689) (lf 1515689)) (node (lf 1843297) (lf 7969714100451206758426) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 33537051025429) (lf 1035953265466703900) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630279) (lf 1022431476971077688) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 14765309990) (lf 909421) (lf 909421)) (lf 3318163)) (node (node (lf 3288670245) (lf 1080962874132348980) (lf 3288670245) (lf 3288670245)) (node (lf 14027415751) (lf 7010555458514021908492) (lf 14027415751) (lf 14027415751)) (lf 111225344864161882050265136) (lf 126450682527749))) (node (node (node (lf 11476770955) (lf 112156226453509) (lf 11476770955) (lf 11476770955)) (node (lf 16174686377) (lf 1080981565830021206) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881991) (lf 9932603412) (lf 122610110881991) (lf 122610110881991)) (lf 140204310257855)) (node (node (lf 1237015) (lf 1026919677798285340) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 1022435872735952918) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8302034753247350751392) (lf 120956614311962) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3506487)) (node (node (lf 4228079631) (lf 9371756733043346669614) (lf 4228079631) (lf 4228079631)) (node (lf 5973286983) (lf 15235334214) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 12348522552) (lf 1958115) (lf 1958115)) (lf 3457387)) (node (node (lf 1400875) (lf 1026932871938015286) (lf 1400875) (lf 1400875)) (node (lf 1071978771065159878) (lf 122060555780108) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 974931) (lf 963865986695086126))))) (node (node (node (node (node (lf 286731) (lf 1035923578652311557) (lf 286731) (lf 286731)) (node (lf 1433771) (lf 1026938369496236086) (lf 1433771) (lf 1433771)) (node (lf 1071978770662473870) (lf 6124985643284297842702) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2056439)) (node (node (lf 11476885643) (lf 1080976068271767557) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 9298239994716249522262) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 999913476418306068) (lf 135804250415255) (lf 135804250415255)) (lf 1148555359906676926)) (node (node (lf 84023517546404981246148614) (lf 102258474139676) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1423171021246464028) (lf 1130491477735243802) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 827491) (lf 107762474844186) (lf 827491) (lf 827491)) (lf 3309881)) (node (node (lf 1288063580033433614) (lf 1144009971319881774) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 7047094345) (lf 1044959922079203408) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 114361557975096) (lf 1859755) (lf 1859755)) (lf 3457393))) (node (node (node (lf 106501) (lf 1035926877187244037) (lf 106501) (lf 106501)) (node (lf 129754184630436) (lf 1144046255204073526) (lf 129754184630436) (lf 129754184630436)) (node (lf 123709085556937) (lf 990879888481452046) (lf 123709085556937) (lf 123709085556937)) (lf 8523800663)) (node (node (lf 2214731791) (lf 125353251864666) (lf 2214731791) (lf 2214731791)) (node (lf 101716973740181) (lf 9372081023002843512934) (lf 101716973740181) (lf 101716973740181)) (node (lf 1549291054346862616) (lf 87970996813846) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3260685)) (node (node (lf 10268893333) (lf 1135009369000722460) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866543) (lf 1022424878290599968) (lf 140200551866543) (lf 140200551866543)) (node (lf 1062975421309026468) (lf 999903581618815008) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162439)) (node (node (lf 29139809902627) (lf 8855446057362144362542) (lf 29139809902627) (lf 29139809902627)) (node (lf 1679563) (lf 7674485122781442850828) (lf 1679563) (lf 1679563)) (node (lf 16980484325) (lf 127558247841852) (lf 16980484325) (lf 16980484325)) (lf 3539325))) (node (node (node (lf 335877) (lf 131948911968263) (lf 335877) (lf 335877)) (node (lf 105015240155279) (lf 1035930175722438714) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 122060555796494) (lf 14430134467) (lf 14430134467)) (lf 16510681272)) (node (node (lf 11879587985) (lf 1135033558995271782) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407757334) (lf 15234859020) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1558312547386998810) (lf 107762206408726) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3408159)) (node (node (lf 6107389979) (lf 123151745499164) (lf 6107389979) (lf 6107389979)) (node (lf 8338874188302428700867) (lf 124805710315558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404901) (lf 14899511332) (lf 132506789404901) (lf 132506789404901)) (lf 3211609)) (node (node (lf 88859811120682653817520134) (lf 8486340042399976734772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960662733) (lf 84671790792716) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175194287) (lf 1818844) (lf 16175194287) (lf 16175194287)) (lf 9060139036))) (node (node (node (lf 1384601) (lf 1080966174076698682) (lf 1384601) (lf 1384601)) (node (lf 11879702673) (lf 9372080998813587701818) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 87970862596116) (lf 1761367) (lf 1761367)) (lf 14020088513050675347516)) (node (node (lf 7748434236364146507923) (lf 1026916379263352860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 1022431474555158548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025212121) (lf 747682204565684250) (lf 123710025212121) (lf 123710025212121)) (lf 3244337)) (node (node (lf 33537050976269) (lf 1144040757645852700) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504451858438) (lf 124809065988156) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 909387) (lf 11811651632) (lf 909387) (lf 909387)) (lf 3514795)) (node (node (lf 7046897705) (lf 8855473082258443518004) (lf 7046897705) (lf 7046897705)) (node (lf 14027382927) (lf 101164465455116) (lf 14027382927) (lf 14027382927)) (lf 132507057660081) (lf 139646432673797)))) (node (node (node (node (lf 1138821) (lf 1135002772669693998) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 125351037190198) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192721) (lf 990874390923231246) (lf 62128917192721) (lf 62128917192721)) (lf 2056419)) (node (node (lf 9887580933094851559428) (lf 1144026463994478597) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550824099) (lf 1080989262411497562) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 14765162516) (lf 122609976533143) (lf 122609976533143)) (lf 3293443)) (node (node (lf 117657878806662) (lf 123151745204252) (lf 117657878806662) (lf 117657878806662)) (node (lf 4228341815) (lf 1022431474957811738) (lf 4228341815) (lf 4228341815)) (node (lf 1859779) (lf 14765211674) (lf 1859779) (lf 1859779)) (lf 3473723)) (node (node (lf 15100813465) (lf 8412553062806469427246) (lf 15100813465) (lf 15100813465)) (node (lf 14564270279) (lf 1044959922616074328) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023323630321834) (lf 14899675192) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424627))) (node (node (node (lf 1155205) (lf 1135006071070359604) (lf 1155205) (lf 1155205)) (node (lf 129754184581260) (lf 8412634134196832010298) (lf 129754184581260) (lf 129754184581260)) (node (lf 132506252353737) (lf 91268994875406) (lf 132506252353737) (lf 132506252353737)) (lf 7986667575)) (node (node (lf 3288473613) (lf 131948912263175) (lf 3288473613) (lf 3288473613)) (node (lf 101167217918100) (lf 1022401787203895308) (lf 101167217918100) (lf 101167217918100)) (node (lf 15101272279) (lf 999890386807996438) (lf 15101272279) (lf 15101272279)) (lf 3195157)) (node (node (lf 10805780629) (lf 1026932871938015260) (lf 10805780629) (lf 10805780629)) (node (lf 12819243169) (lf 124809335013408) (lf 12819243169) (lf 12819243169)) (node (lf 108203214782563847118798886) (lf 999913477223612448) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293511)) (node (node (lf 15369281699) (lf 9371981913024715604014) (lf 15369281699) (lf 15369281699)) (node (lf 1663115) (lf 666609714691473420) (lf 1663115) (lf 1663115)) (node (lf 2072813) (lf 14765506622) (lf 2072813) (lf 2072813)) (lf 3441023))) (node (node (node (lf 598033) (lf 138547525812278) (lf 598033) (lf 598033)) (node (lf 7010555477762724118670) (lf 8486511182484352008250) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564352149) (lf 5903633724897170210836) (lf 14564352149) (lf 14564352149)) (lf 1024123)) (node (node (lf 1204243) (lf 1144046255204073477) (lf 1204243) (lf 1204243)) (node (lf 11511025036863824265240) (lf 1022405085873045518) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980353229) (lf 118757322850326) (lf 16980353229) (lf 16980353229)) (lf 3244321)) (node (node (lf 12483518602) (lf 138546787336220) (lf 12483518602) (lf 12483518602)) (node (lf 13758931139) (lf 1044959919260631078) (lf 13758931139) (lf 13758931139)) (node (lf 15638257833) (lf 96768163708966) (lf 15638257833) (lf 15638257833)) (lf 3342681)) (node (node (lf 1035923583082487942) (lf 918833286070501428) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306960629901) (lf 7969714092754625363980) (lf 130306960629901) (lf 130306960629901)) (lf 2089199) (lf 112159112134684))) (node (node (node (lf 1138699) (lf 1135009369739460666) (lf 1138699) (lf 1138699)) (node (lf 11879702673) (lf 9371909871923351961676) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713788998) (lf 7010555462912068419604) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 139105000063196)) (node (node (lf 10182728842672787832836) (lf 1144009971319816220) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015911276715) (lf 1022401787874983958) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025179297) (lf 96767358402586) (lf 123710025179297) (lf 123710025179297)) (lf 3424565)) (node (node (lf 2214813711) (lf 810743594062610478) (lf 2214813711) (lf 2214813711)) (node (lf 15503777987) (lf 2056252) (lf 15503777987) (lf 15503777987)) (node (lf 614443) (lf 114361021104176) (lf 614443) (lf 614443)) (lf 3457381)) (node (node (lf 15637749927) (lf 9372080995515052818484) (lf 15637749927) (lf 15637749927)) (node (lf 14966939847) (lf 9395732492) (lf 14966939847) (lf 14966939847)) (lf 8892402629997261095088) (lf 810743599498428462)))) (node (node (node (node (lf 1335431) (lf 837768495663366196) (lf 1335431) (lf 1335431)) (node (lf 11879669925) (lf 1026943867054456886) (lf 11879669925) (lf 11879669925)) (node (lf 15101206733) (lf 7010456380421731205134) (lf 15101206733) (lf 15101206733)) (lf 1859763)) (node (node (lf 13758505101) (lf 1026938369496236037) (lf 13758505101) (lf 13758505101)) (node (lf 33538661834773) (lf 1144046255204073562) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191327264458147414166) (lf 693636810013884438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178761)) (node (node (lf 3825410071) (lf 139646432886812) (lf 3825410071) (lf 3825410071)) (node (lf 8523341883) (lf 124809469181978) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 91270202834976) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277117)) (node (node (lf 2617548835) (lf 7896125293534955274286) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 1859804) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 13153894460) (lf 7584194637) (lf 7584194637)) (lf 3187075))) (node (node (node (lf 122887) (lf 102263641554998) (lf 122887) (lf 122887)) (node (lf 34637904994319) (lf 9371864826031473524794) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107619411) (lf 9529950222) (lf 6107619411) (lf 6107619411)) (lf 17114783975)) (node (node (lf 5436219409) (lf 1144037459580928096) (lf 5436219409) (lf 5436219409)) (node (lf 31339772796967) (lf 1022418279878557708) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843417) (lf 101165136543766) (lf 1843417) (lf 1843417)) (lf 3326229)) (node (node (lf 14563942553) (lf 1144026463994478620) (lf 14563942553) (lf 14563942553)) (node (lf 12752126112) (lf 16845635616) (lf 12752126112) (lf 12752126112)) (node (lf 135805189808295) (lf 14765260832) (lf 135805189808295) (lf 135805189808295)) (lf 3457357)) (node (node (lf 15369412773) (lf 837768490630168628) (lf 15369412773) (lf 15369412773)) (node (lf 12249124497688531386380) (lf 675616913946230796) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523751535) (lf 14899773508) (lf 8523751535) (lf 8523751535)) (lf 131950455947269))) (node (node (node (lf 1106053) (lf 963872583764852794) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715618958) (lf 8486529196882861523002) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832836757) (lf 82473304375316) (lf 14832836757) (lf 14832836757)) (lf 2072827)) (node (node (lf 10403094675) (lf 1144052852743716988) (lf 10403094675) (lf 10403094675)) (node (lf 12416622761) (lf 124809334865934) (lf 12416622761) (lf 12416622761)) (node (lf 17114603743) (lf 127553416003606) (lf 17114603743) (lf 17114603743)) (lf 3227941)) (node (node (lf 18143888236557) (lf 1080987063388209180) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369576645) (lf 1044959919931719728) (lf 15369576645) (lf 15369576645)) (node (lf 16175145161) (lf 104464745218086) (lf 16175145161) (lf 16175145161)) (lf 3473755)) (node (node (lf 3288670247) (lf 8855401024664405458996) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132620) (lf 90169349013516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129454063665) (lf 123151744991239))) (node (node (node (lf 5033271307) (lf 1144016568994218042) (lf 5033271307) (lf 5033271307)) (node (lf 1450129) (lf 9298239989218691383372) (lf 1450129) (lf 1450129)) (node (lf 122610110882003) (lf 101165002326036) (lf 122610110882003) (lf 122610110882003)) (lf 1720444884832141374)) (node (node (lf 12147925139) (lf 963869282075574300) (lf 12147925139) (lf 12147925139)) (node (lf 1126004372998078618) (lf 1022408384944848918) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890896033) (lf 882790193923850266) (lf 123709890896033) (lf 123709890896033)) (lf 3408183)) (node (node (lf 4228128783) (lf 8412526041208705155118) (lf 4228128783) (lf 4228128783)) (node (lf 1646665) (lf 16845881406) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 14899609648) (lf 2056429) (lf 2056429)) (lf 3424615)) (node (node (lf 12416589993) (lf 1144016568389681206) (lf 12416589993) (lf 12416589993)) (node (lf 14966907023) (lf 108861046964236) (lf 14966907023) (lf 14966907023)) (lf 974965) (lf 837765197262700590)))) (node (node (node (node (lf 1335443) (lf 98962086723589) (lf 1335443) (lf 1335443)) (node (lf 15906250917) (lf 1144039658134208566) (lf 15906250917) (lf 15906250917)) (node (lf 16174948553) (lf 6125039686479826386958) (lf 16174948553) (lf 16174948553)) (lf 8389566517)) (node (node (lf 11745239183) (lf 1135024762768031830) (lf 11745239183) (lf 11745239183)) (node (lf 33538661720085) (lf 8855473108646722584676) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 720658407778156566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449)) (node (node (lf 5972893717) (lf 1008908577555300380) (lf 5972893717) (lf 5972893717)) (node (lf 8523341871) (lf 1022408385615937568) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132933) (lf 101165807632416) (lf 130307766132933) (lf 130307766132933)) (lf 3195205)) (node (node (lf 11476983971) (lf 1026916379263713326) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 15571116136) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 13959299132) (lf 16175177957) (lf 16175177957)) (lf 3416479))) (node (node (node (lf 1171591) (lf 125351036895237) (lf 1171591) (lf 1171591)) (node (lf 97318524510351) (lf 8855401027962940342330) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107586579) (lf 108861181181966) (lf 6107586579) (lf 6107586579)) (lf 16577798329)) (node (node (lf 14026940559) (lf 1135032459349426276) (lf 14026940559) (lf 14026940559)) (node (lf 34638307680295) (lf 124809334849548) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272265) (lf 7969849206241004863510) (lf 15101272265) (lf 15101272265)) (lf 3293463)) (node (node (lf 3959660571) (lf 1035945568885194780) (lf 3959660571) (lf 3959660571)) (node (lf 13356277955) (lf 1022435873675477028) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 96768029491236) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473751)) (node (node (lf 56628003282983) (lf 1144013269854765108) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793849485) (lf 6789095450437302304780) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735087) (lf 14765654096) (lf 8523735087) (lf 8523735087)) (lf 95666437472284))) (node (node (node (lf 1646725) (lf 1008908580172857402) (lf 1646725) (lf 1646725)) (node (lf 1369121227842846736) (lf 9298194943326812946490) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 120960776290452) (lf 84672327663636) (lf 120960776290452) (lf 120960776290452)) (lf 1711436586065756268)) (node (node (lf 12013723795) (lf 918829986595848220) (lf 12013723795) (lf 12013723795)) (node (lf 1515673) (lf 1022401787740766228) (lf 1515673) (lf 1515673)) (node (lf 53332287299617) (lf 990879889286758426) (lf 53332287299617) (lf 53332287299617)) (lf 3309863)) (node (node (lf 33537051025421) (lf 1080989262411497500) (lf 33537051025421) (lf 33537051025421)) (node (lf 56630687899719) (lf 15235219512) (lf 56630687899719) (lf 56630687899719)) (node (lf 893027) (lf 14899527718) (lf 893027) (lf 893027)) (lf 3375457)) (node (node (lf 3825541157) (lf 1135006070466101300) (lf 3825541157) (lf 3825541157)) (node (lf 14966989003) (lf 96766418878476) (lf 14966989003) (lf 14966989003)) (lf 13577312605488510795824) (lf 126452897726492))) (node (node (node (lf 13624254603) (lf 112159112249420) (lf 13624254603) (lf 13624254603)) (node (lf 16174686353) (lf 1135024762163773526) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 999903580813508628) (lf 135804653084887) (lf 135804653084887)) (lf 140203773386943)) (node (node (lf 3691192343) (lf 1035926877187244060) (lf 3691192343) (lf 3691192343)) (node (lf 33539064504349) (lf 124809334931478) (lf 33539064504349) (lf 33539064504349)) (node (lf 1013431976714764448) (lf 122056125939738) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522871)) (node (node (lf 4228046863) (lf 837765192095285294) (lf 4228046863) (lf 4228046863)) (node (lf 7047028807) (lf 16845946950) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 104465953177656) (lf 2056431) (lf 2056431)) (lf 3506539)) (node (node (lf 3154468899) (lf 1080976068271767606) (lf 3154468899) (lf 3154468899)) (node (lf 999913480043151502) (lf 14765096972) (lf 999913480043151502) (lf 999913480043151502)) (lf 974899) (lf 963865986829303854))))))
set_option maxRecDepth 524288 in
private def p24089 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17a42ac84bd00da15fc01f858b0086094c0208b6116b62c0c56e8b53057a08d43f94e39825a0422351ce390d453c362608f0b886201b2784c2c50f5e1be63ca86f89e0f18843c7c7950f1e1812782c7930e913c0631285bb1e02126a781c6250b761004780c35d0cf639c4296473f8c5611bc39f852c9dff1e643514efd81560b4a77dc1371df3031c0364ef786220c544c24ef58afe09e42f64ef38c0e15fc2ab85eb1de30e643224eef83120cea776c27906753bae18583388dab1b5434c4ee9894e14ce02a85330e953b96772869a882b0e1409184df094e1054773c7491dcb1e4c39c46d78f261b5a3acc13900d9053e3138437098a1d643b387110f660ba42b4867a829b053c00c814c84ff09fc13e806c9dc709a42e382549dc3062c2724e838cb217447414edf8ca60a1c0a38dd5098a1c4e389871d0eb53b7632c86370b921a0a76dc4e51beb37d43a84ebf8c5e3afa337c6570cdd3ab675686829db31e5439e4ed7827207dc76ac0cb00d93b4e38e87129da309941284ecf8df63b363c487789c9719541888e4a9d970dcc29c46758f521c2432886750bfe0b92764cdf70f353b1e32a8147098d3b163cf87609d87194418e8e969d8318942dd86729d7f04141644e6f8eca39ba75ec08102953aee20c84009d730e5c0364eb7886e130a75ac53300a91c0e3c987028e9b1d34383c75d0e0d3ace21b8470864f196c19386869d63168c2f54eaf8b6e39ea34ac6950ce53ab630682f49d5716dc3394ea98b8e17c23bec77d0ae13a9e2e186809d4b171c1284ea3820a3352726c6390d011a46348879c8d2b194c3d487ad0d2a1a443cd87531c9a15843324e618ca60e842ce8e609d43196c108832105f13a7e1ac83d09cf7194c3b28e7b1cdd3a36746873c9cf71d4433986950bee39ea74ec7ab0ea139be32984c7098a159c7374e958ca61d4c3ce8e948cf3194433c4e9b80ca01a40c94e998b861a1a74bc6290ced1d9632787a90f5a1a54348879b0ea63a52349c6930ec93a5626384c50ac217e432f4e9381ba043a6afc5b71bfd12766af82bd19a9110e22184450049125e24e860b092d3a462df86510c520c6c33a4e8f8b8a163a746c7950f5d0ebe1d783ad00493a2e328865f1ca63a2632886250b7619d2743c50d0b960dcc31d85409d0b0e9c7324e83864e1a0a740c1ef03d2149272dc58503de07a472d4e7f8a1a14440e54dcb8eb2372c6ff4e7d8d261d6273dc79b0cbd39e63cf87529cef16542db8e630ce50ea61d583a9004937ce6f987529ceb00840a54e738a8a14ba738c7770f5d39be2fe86729cdb143c28880249cd7189c3394e698f461cde3c487369ccf176c3c2c79d0f3e1e12732c5b11c4d398e1d086511cc31eb434887530f521a543cd865f0bf2130a72fc5b71cbb194433a4e5b8af2149272cc65b04160bd272bc79b0d2a1ea43394e558a1616ac7134e539c8a1ea2728c5830afe0bd23bbc7950eed393e100823a8e7f1de43c4873e9c9b194c26185f90cc5392e14382e49c93080414382ec8ce71944339466f899a19ba723c7511c8b1eac3cd4e438f121b92720c1c90b9a073234ec0430392173470642d385a6015438285338f021a72122c0430a6609140e54e3f806607a40cc81b89c7b010c0f58241039138ee3578e398f321b3271bc0db01b2186a71ac28905e938ce3068619092911de23b847f0c3538c6018813100d938be29a83911c3d38b60f581e9044d38ae2d485a30ab538a61f78e2906ea0f8c19f83d09c530e2c1c683d09c4f196c105858e9c4b172c1d3858e9c3f010c70f4e2381ae03ea710c0d7026203ea70fc1cd00460dd270ec48d0912186a70dc045072201b270ccd3d0bae34c270bc32b1a39385628686590c6e186a709c0991c2316c41134e0f865a0cc46b446d58f321b52706c1e9008606640e64e0b808607ac0e747278f2e1c9a704c6590c62380a213c42700d9381e3278e05098e0b9c3a885fb0ccf1a543cd86669c0b193c38487110d2a1a4c3cd8759098a131c2fc85610ccd380e2e883250d0519ae32b85a70cd5380616e82df00d937fe3288629063a19ea6fec39b00d937ee6fd86670f361a54384878b05ca15b43024dfb8abe158c30282e51bf31e3c3ca870c9bef1eac3844dd39ba613826fac7ab0ebd37ce34887ac9be3196c10582f88e17194438587110d221a4c3d687590ce6159c2634def85120aca6f3c50b0a45379616d82ae9bc70e543224dd5828e0bb26e9cdcd0ebd29d65528a7515462a7e32b8a9e9ba304140c04a9f8b5e19aa53aca7514ba0c5c6e98de294eb19446ea8a750f361a543d48de494eb19446f38dd10cc6199430f861d0b2216744f38a9f14ea37b60db8de98a160d642934dd19bd637a430e8a9f0b5637426f5c65b04160bea6f4c6510cbe16442cc8dd1153d379e14489e70c3e198c18289629bcb19dc3148a209bc7376c4b14de18ca219dc33c85f70aba19826edc651027e376c34a879b0cc617dc2fd867705ce377e3d68ddd8f3e1c2a6edc6510e121ea417385ff0ced376614282e49baf195c3354dd5863a28826e9c30312c537461058dd105e2258c18289e7036e089c19582ac9ba3196c17a828912c60c144f34dcf8ca21d443a986950d221e6c3d6865f0aba19ca336c1470402373c26245ad8b5a195c267866c9b9f180c1764dcd8f561ea26e5c6930f65) (q (ReplayFast.packedGroup 6 0x1a72701c0431c8136462858e809ab301047494ca38cb638d25afc0311c412b360f78e2e953300c471147798cb2380a0e4c0430391072e02181ca839b010c0e641d1808607421bac04506e91a1632c86848d07196434146878cb21a1a340c6590d011a2632c8688839f010c0e742fd8cb60bf204cc02f0131068e28881a2868f143c1a340fb806203ea2a0c50d0a81042e020810a821f0104087410d80820432050c03f0141042602081088a4b142c292453f8a1a14fa29ec50d0a7914ee286853a8a73143429c41b9806606e21adc03506b50bd632d82f485ef196c17b42f98cb60be217dc65b05f5149e28585268cd3195c334473d8c9e2a62373c03319451b962cf8acc8a63010c73f409d944a0274504823d9422164432785ab0b62286c4ff861d0742197c7238eb6813b2884504862b1306289408685310b9e289c18f8e890f5e1e5439e87790a86193425086e7021a288450485cf0ef2260c513831f1d121ec43c486e50b7a211c421837f0a562d7c6b18cb3047a079c080809c96bf04345108a090b9e1de4295837f108e210c0f28b5f00c6073c7b18d5296bf04345108a090b9e1de40f2852b06fe0d742be8581108a01b45af809b01520ffc510852b06fe150c3268a09108e210c6ac8d91196232dc7068e8105a632a450d811d0a2a315c22c8cc69b2304040b982d30326347a6acc4ef06752d7e2c1884710863a5471680b71ab11de64c18a27063e3a243d887890ef218ac2de8509108e210c2968f5506be06fc5af8d63196635dc08083fb1866027604e82d296bf210c4238983144e0c7c2848e890f621e243bc862b1eaa06fc2de852d06be2d7c42282351b22286c2aa806d01463a5677783fb186a3d7c6094531944228942988b01021a210c4238a091306289c18f85090c563a243d887890ef23d540df85bd0a5a0d7c5af88451b22286c2aa806d1d2a137405184db1ddf33547af8d8e9d2b3d6450c4d918b3218747454b5f9b8636446bc8f6119ad2c06504810d0cb218c43418b01142232cc5af817919de396e191814c96bf19643188b5e96031964510862b130616f4284864f142210dc72d82350a5e1dd43cf87531d2a130c0bc839f19622c042c7819f03a1396e32c863114222d7e341830b064627d40a38e950f3e1b1c77781828a6328944228efd0a62353c5ad8b59039e38340e8819f1a7e008c2c78e5b074e286c1ad85151ad514c65048847108604340f2853100c6028c0e78d591aa632c41c38f5e8a6307942a18a21141218ac4c185bd0a12193c4238843021a2d7c34d8a27063e19ec3d887890ef214c41ae837f1ec6074400d80a108020e9c5088e6113fd3d8e6ac8cb11ec302dc7afc10105a52d7e327898314422d846a98b5f03a2067c2c7869b074e289c50889ff063e398433d468b8d16003277eca21144a211c421810d03b614ac7af8d771ac635bc6598d6d022e0e1c1fb8efd18653d7e2a1864d094228842958a090c56260c32782330d36289c33d87af0f2a1cf4373c46f086e284234dc6310c8d098e02a869b0f261b9c13140858142020c042858e9ebb175c6ac4f5b838204146584f5983220cea1a1c40508060d0c1ba4f579a4a367c26f8da29eab16ec2974f53840e02fc06282531c1a08a27a8c6090c893d3e2a886449533194c3288a989d9718d42e2850d0a963b2a33dc5bd0c4a19ea7a6c4bd0c91378e61d82351aad148e6f185229e9718d43244f498c6a12ac32449ad8b7e16ec4d64f4786b62d4a66fc12d02561922228c4510c35328e02e80170371309e66f8ca302f2309a7a2c013002a052a7a1c5c5083217c27a0c4bb0c893cfe2e284250be1107e2e28557083e17aa333c64f0ccd22d60a188b48f531eac3d48dfe9e7737343b44ec58a1216f43168f3a8f3b3b143ce4f3d8a8617b279dc1c10a5d19d632786749e7304741694f2f806200d4797447b88f6192279bc61d0b32198632786609deb143477a4f3584f2082c1144f338c623be2741c6311d053cc66a18c7d053a35f2797c4b708c93cb60ad8b049e5700c40198dee8cc7193c3314dd98402376277ac54b0c663bd211dc25904753ca66338bd302b6338a793c5c5084217c2722c54b0b8217b25e4c437098919d63308e450ce92f063848bc902b63362384c15502c22f02333c6670e1111e623c861a9e4b1954100830d05c93c8e4178f2185b60ad278fc279045d3c762c185f09bf337e43024f1b89a6140278cc1d5169d3c3e2e284210bd53be62e186829deb170429d47518ea21eac3af84e09de718d425786449dcb171c13885ec972709e45c94acd8a162b325c9c02f006608ba566c5510a4510b6216802f00663bd42c58acd0bd208a25bfc4ab09291dbe3c4876e959b15fc5664b53896e118257ac5bb0a592bc63c9869b00a92b667728054885b15fc2168acd84f217c236ac0550daa06aa3b6c76d0f2a1e82565caf115b22b34247816d15952bc60b9816f15e2123c58c47ff9df61ffc3244ad196622c1c568848f02f22bd235cc7970d711ffe09a8ef88f1b1e7c3c68604885b3bd4779842d0c0e3c3c32485e91c022e4c5ad86110c0e162c2bf8041007e010c0228b0315ba2d4c1298b7f093608d423587fe9e2b1d1c357c7990d5d10b6218842d1e293c5e1c184a69e2b13445cc4f1380aa023c77f86988e931d243c98f118d9e0632787c4250c86) (ReplayFast.packedGroup 6 0x18d45108ec105ba1644512866b1e6516463d686911cc216444ff4f43942213645048f65144a02747a18f529ecb18c42e78683086e2884315809d15a30c2c16d8323137a27d430f8301050a2b422c8c2db137a187c331865f0b22212442282db05be38044de8847012e0c04115820b13e93d8e25b8644841f095412b820f03993d8673c84c28dd71bac34c4f5f826203ea7acc21105e93d5675384c69ea70274318864503f619ac2ad4f438b5a27fc32085cf14221a0c79ace7f0eb63b4c18582db1c120c8c4de898313ea244c17f878a9e6712ac2ad86449d27142c1ac84610e7f38dc07d44c18d321bac130409d9442027439f8e9304de282431584c1020219346e28a270a8616ec76087b11d9a14b42358cd50252049c6ac8d3b192634440aa89129d271cfc5088a2109ae289c760809d00ce1304326855b1d26289473089ff082e063c7144efd8996140a753ce470cc11cfe04e8ea700ce28840808a271d821eb473c84bd0c9a1cfc2ad4ea79d4e136c04e86311e9937d60c581411be93ade08386b90d1d3a9e04e826f8c6a12cc324409d944202747538efd1d6e289c7a4810d141233545088ec1086e09bc23584b71b893c7e103858e9d3f105c1d385a909963a7a77eca2114223bf45138f491e062822786c5a91d3d3c0e7608f018f5a39e4709ce130efd3bf626b8ea69df3105c1d383fc9ddf12dc326426f8c561ec477787ae84d709bc135806c9ddf3b3476c878908de150c771c4a10c991cfe39f8ee314491cfe2d3873e9d4f3a9c5108101144e3b043d68e791e9228247718a250b5a27fc73f8a109dc7284470987649dbf17447104eb7864a3ab62e886869d4f3d24753809c9beb13146fa84e29d4f382426d4e998b5a27fc1d08e13098d3a5e2ce865e873f16a41cf4e958c721de2749c5a70cdd3a2e2ce8e7f1d03391c32f4b018b9e388250cc0c90325027604e8983144228647318a27063e19ec20b89ff1422398451285af8b5e19ba50cc09d14422c040808983144e0c7c33d87b30d2628642048e80960307fc04e8a190812260c5108f491602289c18f867b0f661a4c740cee112252c06504809d07d22124422869b0a8608f458080cb03f201b273fc4371ce70e842614e638c6239262e784d70d010d0e31c84d90685385e688816d19a937ee61581751825376e0fc855a908f09dc6ed484381ba042239fc669099e244c50889ff028215c61d084c6873f0d646f343619aee370405b826286bf16747454203892e12542248108813b3d2404e81ff953e28920dfc20105d9040e0b98d3a820318c41a1409d8c9e02745108a090c56260c2de85091092210c4238845020218c42e7869b0a8607e4508806d086e028c05e864909421cfc1ae835f06c210041cf83a70efa27fc3ab87551cfa16747668ed90ae214bc759820303fe06fc08143438b9e1a02080c09d141204341a181010a86385a080c983144e0c7c42188471b1e36c46e08cd503ce0cbc1c381011bf634ec16980a718950d0e4c18a27063e288433d87b11d9a0274504862b0b7a2124422852d06ba0d0c724806d03f2385e70b864c9c93031c26d84b71c53140c5088e61099627fa70bc4b709b50d0e4248dfb0685384e0a0891286870d0c1ffc58107fd37ee4248845017a376e13a806c8d170cfc1ba409d90922a7c04e41038202040c345868e9bb319447804dd58ca23c0a336c3130cd92b463278dfa810b00fc042426784ce3d4a39fc5090e7d2b2e5658ad0979310bc7864af5861e3b7a0a7c655029d1eae0178e128a47142c2914415816a10523cfc6591d591e662ca8e628f2f011471447958606376a3c9c6551ba91e462848f548cf7194433d447b8c1611ea384c1630e111e2e32a8dd88f13142457a47878b4a3c7a3c0c5a51e691dfe3288bc88efb194c75b4773861a39223b5c6511d2d1d9e1968e1685d3195417445178a0e145a076c02901d914b6284852c835700ac0d5434d805a0d321a5c02d0695023e013808e8123009c0484093804e024a083c039020d03c601480f0838b00ec0e241c78076071a0e1c03b038503ce01480f281df00a40774365807a0d921b1c03d06c50d9e01e83668cef194433b452f8a1214ba3aec79f0ed51a7e3d5869e8e5b1eac3b946f58f561bd2362c7ab0d891b663c086d88d4f1e0435346e98f021ba2395c7810e591a363c9868c8e431e4c39046bd8f261af2358c7930d611c763c9872a8dff1c7437f46f38e3a1bca365c71d0d951d063b387408d931d9c36446c38ece1b0a3a7c7890ef91c963c487868ddf1e54377471b8e361c92398c71b0e9d1c7e38d87308e331d7438c46eb8eba1baa36fc75d0dbd1b6e3ae86da8dbb1e6438f468b8f2e1a2a350c7970db918163c886048d3f1e2c30245718efe15c202ac6a100a91a6634f80548d2f1a6402a468f8d2e0152006c68f00191a36346800c9c9b16d42848e728ea70c5c0a382e70c061944174856f0bfe15a472e87ad0f3e1d4c26442e58caa0b92176c65505d90b9e32a82e685d71954175465f8c9e197a332c64f0cc9131e32984c68987194c26144c58ca61312264c6530991146628385188a37141c28d451d8a0e147271cc0411c71390632c8f329c6b196477c46578b463d0a216c657085938be1038ee29c5b196474c4e238cb23a9a193c5d1064d388632c8e4c848b07ac122469d83d2))) (q (ReplayFast.packedGroup 6 0xc747f882db152219342dd85431bfe1ec43d68ecd1bba3b144d08fb714920a1c1818f929f733f747f6873d0a0a13ac273809d1f723f1e314831d1fde3f1a7f8c6331f9d3fbe18e86291e823fba7dbc3211f6d26ae7df8e7d0f6637fc2df85bb13553fbe4a08fd51fde24027eac4370506187c7ea8e7f099624ca7f7cfcf05b618cc326833512c6150c19085bb11d639c46ff4fb9951210dc317896b028213143aa875b1cfa3b4c3d28fd11f7210dc0a084c50eae3b347e782db0c66193419a8aa50a860c8476289b29fdb134c2824feb8642099419b4fe98c6a3f3a06dc61f01b53f9e0a089689fcb0c0c70287529f733ee45324fe392d627b418284cb0cc2167453c4fe18882126a7e8c96b13da0a0c30f83051fa21e3a7efc2830c3e3f4a7eec4d70a093f6e3188fce93930a1c4e44fd98b3a3a9a7e8c55f0cc13f3e16d86488f3f049c08445058f3e136c28280ff1551060e3ad8e7d1da61ecc3c985691bfd03fe54d8a9509a225a40a0818b0762027418e84670ed61ecc36486930306060427284e3015603fc7e745058f3e136c04e8fd1152e0c743b587ad0d2214127ebc1b70a49141631a809d063a253422084ab0f2a3ed452489dd0cb60b6c144864b055e186c2a180f901ee143428281091bb22a427e8c79f1fa2136a7eac6290eaa39f43c787b30aca37fa738ce711d893b3e31681c11d8a3b3c1614fd38a1218b43c74fd180be13427e7c38508263b9c2524fcd85120bda02fc05f0cb605347e28b1a9f970c3c5324fc98c523f1e5688fc5828e05044924fc382823e927a0c14115a31d9433b405f88823d24255863515a20b7c16d86451d263d0c02f8f409f8315bc2634215842a0be27dfc4c7098a0e8421b8a6a9f7b051c176856f1d8d3eee0db85269f730c3c143830305cd3ede1088ca29f6b0c1430f86629f671a7c3cd4fb19d3a131a7d7c2cb1e913eb61438ebe9ef73dec23849c985062722759c58d0455269e082862f1d651e7e04e89a7151a2a544a6818b0c9e3eb43cf8a49029a0c3c09f8d048f3f25343cf89a11e020c644ee83051b293eb61858323064a29244d0813f0ee61c443648181020a136453e4fab861e0a1c1734fa98316338a7d2ce0505cd269e4d38f9a9edf04b408649a79f3a196433e867f064a269a528c6cb0eb5269e185814d09a202747b78fa502823e9c4d3818b19b216c452849a7953638144d34a51865a19247a6845503260e9c4f1c41b01820f524d3c9e3134e1e2c5284fa79f4e27ac17f8a629f4f0c1418189c89f4b194c480896911d624940a383011c0a1dca7b7c2db0c8e19247b7845708aa0abc15a8617051607d40e485b103ea0e9c2c781b70436156c1ea83e30a813e8e1008af49f4307b40e74f9f80c6019c0c9479f8ba208443cf4f9d86463e6e3188f998b9e1a0a7cbc06506b5391e72384c69f2b01842194f93827e0b9a7c8c289055d3e3e09481089f1b1abc34b4f8b836e3e262d585269e030c8c29f4e57850a0baa56cc5d30b1d1e5618b8794944f0a2430d4a098a16186a4facad9082526f63d686910cbd260e2cc861d0cbd14fe1058ca2847b06b411341fd8c6614fa04eca11013a07f43408a27047a282431384371e0219cc33b85bf06160c5c4c189f50422328c4de81ff0c3e27fa709c549073d1a0631b85c90d01373e1908f5893ff373c26185610ace212672b865e83fb07f426b8a271422134c5048627013a172c42488450c663de425b86491c2619dc1858317063e27d44c1821105be3804135809f04a90bbe16d864683fb027450881fd09b608f6220809d0c760dcc56884ab1e92196c24d89f50256051c08480dd163507f60ff84d9141210dc76e81fd09b2282431b86590b96143411e858f07de0e9c29c89ff0a923a2c30e8a1a83fb0c2c424884503fa0bbc4fa8147098a1d6c10682091da6110c3c982811c290bbe1778213042a110c70a4e8d9d1a11c27c3c71d0e713e0e6e684c30ace19ca568c6330a1a0dcc2208f4909562b4229fc5490a7214fc2b985cd1b2336447c181c89f0b394c330446f8c661524322864709420b74237835d0a7214fc2b98e031f0706642924f8182da11c27bfc6611d920b9a7bece9d09853dee3a086049ef312fc2a686449ee7110422e4f6182da331279ac1ef03913c0e3d2865e9d3306840e44e299c6e0a9c07d4ad18c36126c510c0df1ec90276508809d14423dcc50481011e06289a2c8cf610f59036e1828660813b28845688a09013a135c2c8409d95a2036c512809d1412284426d85cf0c621a0c7b785ad1e6a27fa568c0db144a288426c8a2714223b043d68e791d31036e568809d00d2288425f84d7144e3b0420e8e29142213ac73089ff06a6119422e80db0c1603ec16d8f6e9eef02142004ad1813a28847b98a090c56136c31885cf1ede1a0c508843715a13dd66998d2d08d6329a7b9c09d108a3d027b6c5530a453d0631a84b100d601a403284411e82386c1cb8f6c86ab16a41aa8de69ee302040504f6f897619227b6c4610936035408443e787ce36ea7b5cf430c893da620b84cb09f53d9e06e8f6582560422799c4230a0102767998a21013a28240808591944e3b047808a10813b3ccc04e81010b22289a799cf331442134c26b8a271d822844709c7ad1cf2289c7098a089ea706447004f4383f6156a799c09d1e86289c26d85919422) (q (ReplayFast.packedGroup 6 0x41661ac86e4a0af150c1cf5055844e08b413b80989bdb16c46f6505383ea156a6e8c31d1ba1414630682aca0031654332497381f20ea44b94975836e16ac11347ef8fde3a5c2fb8e770b2a187c30e88e312ee25d43fa87f712e2263c16d81b70b560ad429382ad01f203dc1a8835705160094423820d044d25d64ba828905b6414c1564fbb8f3219ca4b9c5a907a20f646f380c50aaa154c03647ef8fde16544b988e312ee26324bcc22f045606b4106802492ef0c0c33249738fde16542db8e7b0cbe187430f89731312050c46f497392e625e41ac897692f316c47dd8977931e050c473497392e2050c46c47ef8b2a16dc828865f0bee187430f897712e61fbc3f68e1306b20e7c4bc89750a8639ec339813d0f620e9c81c8ecd0e4a14b42ec820b1caa0d7420482fb07b618641488095200141462ca865f0bee187414482db055a3964185905120a706dc4cf505195a204f46f54f3b9e761462827c5950cbd413630f83010cc1412e2ca90498c3e197a823c3a7208b16c41e850438b563f5a3bdcec503821dec37f82c89d33153c74c854081c338e406f80e10c7b18f430d5041853a06aa81fce2506e919060958641021640f607080df0c3540ee03c80b90132028478fc3a70ba63c7a7f3c0d101e10f6e2b9858107a90f4e7f3855a879f0f6c2bc83d2877f0f3c1df858ea0730a3c10982fa8d4303b416787070d69070e35081c30462028228fc51f07860d6a3a4c0ad004e00e406886970d5e1b0238fc5e50bc2163a360c16101dd014e0298051009a1d2425144058e3e1b021ffc3ff08091c6e26f8dc48d570d2c38d86aaa06f0ef421950358c16117a819c5730b020f5a78fc5b11e3d40c606e8e389ccf1654733502f86fe2bc2816c105200a333a1dec3bd0796163a815c1df005600e408b8eb4a05318cc30d444d889a186a813c0d101dd40960ce81b8a0470aa407d502183d2072280fc0ed000a023a80ec0d302b603ba80dc07b01314066043814aa02f071c35086d28db71b6c35a50159cba377e6ef82e4a02701f40628098a02307c40dc4e679cce197a75cc0351d71403e3b68516a01b17fc1724d198152029c68c4c21816a02ac610500b870a2e1a345c38b0d1540260cb81aaa00f0fdc2a0500582520432801cd95065a35f2800c34700493ffe03d814a9ffb16fc72e4ffb85ee0be430685830d053fe635386b29fef0e841dc4fed9d6a1d2c2524fe38c4e19da7eac59d0cc93f4606e810a9f93159c2614fc78f661e9433c86770aba3f162fb865e9f870414162405f953e017a7b1c75b1cfa3b4c3d98f629f7f172c31d83730a713ec63d68ddd0f253de618f86769ec70c5c33c86770ad217fc1764b01863e2c027a3c5990cbd364e180878a960316fc33c4aa58a861462528c0c70325288618982010f2528261818301120126ae103822a8a0b081c12a4183828e0baa07fc6311ec5017e04e805f152a03fc531830f050e051c2828aa90306131c2b785670f26377c6ff4183850e0c3c0c1450580be03fc04e8505152a298c1878fc5064a26c41008af5086e2c0454340ff813a017c282868715522a544b4814101fe132c53b83a1098e39f43d98dff0b6616fc4d887a984220c847508f590522052c132808104a903fe02f809d152a25a40a08a9b01fe062c5438327863a04143bf8a510301017e282805f064e1ea2457c1c11d7d1ea6524894d029a04fc68847038e060b521b0c65f1ca619da193c05f0a0a22bc455894d013a0c9c54b8629063a0d8454684b713561ea453e4361831619dc6d88d3b0f660cb419786931b1e35dc77084e303c60494204838506c10c9e1918a0914420c6419389a094430c8c6c94a09860a14fc4ee482b86063f0a24ec4ab0939017e04e8aa500be0c747e4449d888218d47a484991442186a02fcaa50c9e141404e805f099612dc24e89ab141205047df8e7d0f4a1ecc6ff855d0b76036c4f3882b105218cc7bc86491ea63f1a504c64f12823f5448049ab896e132c32d84410c6a3d2424a864509320b7c1c881090042004414880d514123d1a24ec09d1f6e0a2416d8fe91fe20abc1568e0d01f2043424e8141135512764a088eb1f62258a02fc09d154a0c74314850509a2017c24e8fd10c3e3d044804fd1863a18a456889ff028210dc4a0449d813a0a2416d82af055a115c07c8ff1021a383424e8d8e9f6304147f64e51895e3fa2552c09d1ca22a94532830f050e051c7d2830312d52a967288aa513da187c7e884cb12d63f8c53c81410f360e847d84fd1954a3944327809d12d613440a0805f151218bc21b84c50eaa39f43d28fd09feb15ac2614aa585120b6c15782ad1ca23edc4d9850505b602747a4845701f22a247f8810d020a2a947068fed838232ba728c5051ca23fd27e2cfc51fd93fd67e2814d1a213946282868786461a14343860d1ca13fbe31886849fdb05346814fdd80f200927dcc5210ab5141604e8fdd1fda141454a8aa9150e0c743148105086e3ee43aa8e7d0df23b643d984751bfe0d742b485b30b7e16ec57a89b11546298c7db89eb05063afc0dd8fe78c6615027dccfe70efd14167f68fdd0a0a139c04e8fb9152e29f44a687a9820a18a418e8fef13ba0a0c7fa86f9058a0b2c2658a710c92167431980db15221e6c2dd87a89feb1e843d780db0aba37fa7e9c5bb1fa63fce3d78dfe9fdf) (ReplayFast.packedGroup 6 0x24286ec21b0b1d436e1de8098a1b30e3c03650d78176004286ac3c501314236275814d0646136a117c0c521190896112857b045d1016083840506c9434e09b8b08a1a314a40e650cf82c243360c6901f0d99432e29a81cca187056c86150c9879a0262863c0c10131431605883b30121430e0398090a18318e426c8684a17f07ec03650bd8e0e1afa85dc5510b3e17b285cc6cd031942de03c80b9013142d60fa8e1aa16701ec3d5502f807a40ba008c011002a01b2858c19d0525003e007801300d9407e77f901e86830d041ad42a58c6a18cc1ba407f854a06e203ec07d00fe163a096c48102591d36253874d05a942be290835aa13f00a484f50ad8052047c1c2909e84f7169413d412d825a3f42584c02f018201b2394c3e107da163a36ec379067a0d8c1a586dd0e510fe62e98b0884930fc41fc858e847f08fc124858ea15713ac0c950a9825a12040854f158d3237f638382ce975700ec1bf852b0d32071e36f81c6957303bc78a84a28e571104255846080071cac75a800306c52abe0658dfc8e131c245d58159175d1dd655c816502b22aba3aec5190eba1dd2852c5872149429e0538ad4a14b08b484a822a9e3318541a4846081270ecc058809296830a6c08e80ec96732ce478c8b40a1470a7c80450a18246046c574509f9d6a1acc077509d81722c2603c80a095732c240ab8ab8a13700cc017822c8e0b3ad438282d4a13302b484bc073011d2d8e5b181591619425628585112021424e05b80a915a94246267835aa11f02fc03c908d8792026259cc1e103b62ce236ac1970da92b96572816302b22b7a572cae502aa2c22845c0ad016a2aea80fc6af203d2d3e5a78ab902c22b925a7c163169d422600980590131421e155908296af2e1c26f8b8e969f05945564b45968a2d5c0eb8b4e968b07940ed8b44a0f30e3c83c4b8d970a137c5c6508595d2137c5734493824e124a841c50b0a221902840c01901312c9e28a8b2684c702cc131507f8c12185424d83e3093141f62b784c8a0f710dc262427b84f617c283cc50d0a1e11f41ba47c38f861f1403647bf8f7e1f040364b9197222e2426f8b349f0f0f041c9835a8a6f00c429b48df965e2afc0b0815715d6237c5894ef19c7e0942771c60907363bc2320c1f3037114de06b807b1cd9121601c8485182514ce29984a289173e1c208448595ba2b6c01e803b187e30bc24585350a6e191432384850c81387e2d58de6891700ec617803d187e2b7456d8ee3039a007c0d0848b1c3e042a771c03d187e01ac0338ee3188a12141ba802102153b8e01d8c2f03da07bc771449381aa03ea245c48b0926186a70fc06900ce387a83bc1ed039941c606a81270215084e147821305e93f662a08f350a7138b62d8822c91bf04cc54c484981763dc22f1c5e70bc6163a291c84911d6148c71688ef11be3f644704e2d864638b2837c5f3066219327a3ce0100da15643264f3b8c52397246fd06f11de212447588df0f3637347608f3a91bf41dc47680e11d2e237c42488eb20b23d1c473506789563fa2552c01f0371148e83388e1109223ac3df87c10a46239c83388e1109223ac5528f3b9d9623a2552ca9f11da082c83888ef109223ac76087b10ede2a9442488eb0b4a082c83388e10c6a41c447780e1153e23b42cc84ab0c8a150c2a585e911d2089c76081a51e75148e31a859f0aa23d3c29286470a4612cc0f9806d04f2082c11580c50be52a962d280e10b3209e411385f3034a2a9283bc84920d623aa83ac50d0c7641b2839c461079a117a838d06711c241be31c884911d625ce2e18972a0db110430d4fd9909223ac7ec88ed20d716846eb4fd981c2238c4ffc627086e27fa2facfd91cfd09fe13f85f38bea15cc2f950698b4610a42f55067a0ce2a7c47680e111c610dc26b88ef0c4e27fa833c467109223ac26d8e35864638d43068e58a0c70a0c317869e90932124477863112e621242e788eea0c304ac086505f86e618ec24a4f1195e23c4282dc5ab0455212654f88ed0b2a16dc4244fbb881238962a185d890932a7c47680e111b618a44244e218a1a38924b9c3230d0523966e68ec08dcb2a7c476466f8d4a023a2d3c5c31c4106c67af864881c3038447281b111ce18742d788ec8363038447287bf0f8219bc46f85a90b4e23b430f88d9096e132c1ac845d0a4e119422281b112e519be37288ed0b4f169c070866f11c91b9647180e111ca1b944758f0f8b3e154478746e581c2239425b861f11b217dc7f88fdb11d223bc2dd8fba8a2739f43d2866481c32a7c476861d11ce142c28988ef0c62187c46c865905b63f3c3238f4911c2173c34188e30646038446e814d11b6051c0828c9c88e317ec2fb85f90df23b641628471059612843244513a0b617dc37288e720be23ac2058eab0b6e166c3d887370e4a17642899066a0bf417c47685a120c51b9682f88ed20b617dc2fc85a70cd2238c7398e7d0f663aac47586e508aa3d3c3199060a0cf0ed41d088e2a0cb16dc2cb840b0bb1418e82f8dd711d9417e30e861f11ce236482f87ad0d221fbc4758fd78b3e15447eb505f8c3a239c82d85f711c639dc76088e911d615242cf8d911de9416e46f905b0f5a417c476861d11ce384c830cec111d1417e2d688dea0b7416c46f505d8a8609642ed505b8d22416c2d688eca0b718743f788e711d6)))) (q (q (ReplayFast.packedGroup 6 0x12dc7ed4a31948e28c48b98922946346a48d88a5f099613ac0a68a47124628c40a0859d0742131c0d68ce31cfa295c3d2866501b6058c4e38c5f08b63e2a85fc39b217d46ce1a18a3ca34f05348d351b1899a248c5239173829a45ca8d7c3a10b2146b6204855104f217ca8d5c9830cbe295c2ca905914b946a6523814d1246469e0a08d10a34b110425584988dab075436a51a3821a042431a903ca34304bc54c519f85220bf28cec6b301e1120e24183fea3370e9c20c83d095b3084456c51838b8e081c1349183045538963928e24a293034484f45c18b3e17020cec5a3229101fe0ce807ea1df187c877519984ca0cea8cbc11b213d459e14391670b4d462619d85f105ae46228cac4290b86447a8c9c30f05d94586143830f02da0bb27c9c287061e3e4a792c5b50bb1169e1438f2489ab13542d3507d867e0d6a2f7cddd1cf241f22e0c5c10bdd4176188916092eb410c82e8974a3232a7c4ef51798332438a884c27922f11c2e14381430e1644228c7c4a108b9442617685690ade44228c6c10514fd462e1a48462a3130b6478551818952134c27d50138b4a09e411290f7044e404c88f47b59da61ed43888e7d086e39742b384c8a2eb10a48c04eb18b8a3ac2882c5a51dc9392e1438311220a19847259174a30f081c12951858af216042f6497b85fe25ea8c1d0b704a546062d18270a2ff085c10f858ea2fb057c5e9517b867638f419a51798b4a3c9a0dec1bd1e2145de2e3911ea0b7082c82d5175a20a3e12725c79b0ad237dc72551738282343a29cc5c10c76151c29c516da20a3e142b4916c8ad70a1c329856aa2e3037c087516f8b4a17b28b6c66705c945762e0915c9fa716dc7e9516b8412438a1b8c3710a813ece2838fb313050db61b68346a2d304d40c9515f84ca457a8b3c1c10e1a1be41615165803e0522758c4191d61458e81e810ea2bb167c8ae51618b6e26f28afc20712e941f683e82ec9feb197c6fcc7a10f361e3c74e8ff48adb07bc0e7456b828e15b4264856f0ad637e43c9456d861e0a1c0a3856c9be71dfc6f98e6aa26316dc73550c784f2195a754c07b218d09c61388ea8a02b0c542df8201202928860a38655226228828aec5470bd9456e13c8336a2b3160c11551578b4a08a28aac5a504553ff618a8ffc8f170c043c5515386263b2288dc20722351d0e31c861a8dff1bfc3a142b3806600c415946898c1a1a22685c1471ec61312667cd33199e05b4685510b9306254a3c5d10b0f1544462e39110a2a30e4424b514f988a05cc667514d9a6e323c0b08bfe8bdf151c2f7514b8b46106467651498832451e1d383d4a28b051c09f8950a2870e1c57851418c6614e289fc60d0c9544f602180450a8144ee2c68228876f0e841db51398332072a1a6c7390e420d32897c509225d1b7e0309080801b1b7c00651378eee3b1289ac4c9226715bc174415180f60542898c56d0e1a13242b5878ea25f18ac3c7512d8a86410a0d1c28b03451d6e2e791268adb19543aa875b0f1e3b4c2b682ec834708240d15127874e449a895c033005e0892637c13f028e253a00ec01d18dd33b61d383d698df00840a94bdd98de33b40ad8bdca253082c14482faa24f105c201512580fa026282ad05500f608b2891c5730b020f42890c5490a7718cc29d4e75803a39d21b8c04506e20092128c5d304a13dde2c185870b1a3dda719ce331c72127a2c8ce6b086e164288fc279223b16942f8423d841208f2093d061021a049c157511b8b8e09a42d285ed044e391e2a181a50857166430e8518835b0e847238982834706b40d144278856109a88cc1411cdd445e2d2820b044d44568879038a22718c43415111840e16942c750118b6238b4808822aa21f006c00f814a9eab0e847aa475d8b2615143ae910c9f0b3e1472e4f0b885e3c2a764d04d1d92364a886c5451d891d36092874ca06f031481b50298a1a40a26ecc5091bb137562848dd4937b16544de4fd38b2a44325d5c1db1755000e01e80028d4304743504e998c1a3a62328c6511fa519b632a866c8e9304543a4479f81aa1e7a3bdc62d0ef53cee2db8f3a84af07dc12b50a383aa428a360c11b0d81440608c8fe6a083077c82050e383ea440228fc39b0a3d432e1d590e280ff07cc03f50af872e42ba852c1ef219540260ea9008a13315d48524d1982ae4262610c0ab1a31237605b8c208f2318943c847898c4a1e223b9c6550ee5121629188dc87f302e41fc4037806e1212216c57708591a760cc869c937b26f479d50f5851a43d2886cf851e752ae608f8ab8935709a44d5510b9da61e9c3314e238c62388a884c4c7220f37cc72e51058aba158c80a475983ee1d62881c03902322bc2880c521037143fe0928af0a1fb16942f750fb817a3dc2351c6a3031943e606283c9203543de2b98583044d2abe0fc8aae810f0224043858ea1ab031486a50f585160092810c19920410ed62ce83a10769289e32d8a26a1e70a2c14683aea1e308fc05e80848f0b1e142ef50ef81b60a0c7d944958c16192223dc4970c6a11ec24a425783e60892127c2570b06093a365c6cb1ba143b61448de48d971b2c3da8dfea1d71e8c3b7851ca1d304a442150e79d86374436487b2a1cb168c0fc85e91d720f42871c09521c3083404550278226409a86fc48f0215024603880909bd316a46f44091814a) (q (ReplayFast.packedGroup 6 0x128c773873115762b9c01381610fae01528eec0d3213d476e304864aa3b300445bc850d0d16123c3a48afa956f07ec75c4ab39566421c55b51c78082471a773c38508223b9c25151d78a1614342ad85d508294756091811515f9429e2358532969300f401d8b489c6302d4853401180222cd242cc1fb1c610e56285850f072e2162008cb7900220e548e7c4f9239d0e5622a8459072a15f42c285750a1a0f5c8e984ef09521a2c1fe51d381824732008cb791ea2474c6dd80c90c121924285850f072e0d6c0fd82db0021474e285850f072e0d6c01a86090a1a19247a18ebb0ffd47262ba85870455452627891c8a1ff044c8a44b9f8a1614345cf4ddb86fa43fa5cfc5e91bb50e5630a850b0a1e0d6c1ca845e893f2e7c24f8b88802318541a9845f025e004407d4e4f8c3a393a7cbc50b0a1e01ec1e68f97219146c602080dd2361474627691cf8192473609b8192a39715f42c28400a39304bc50c47f385821fca7eec03f1fb9471e06a8e6ca38b2a7c268500b807e402a1c6c50d0a1e0e328e1c0bb032546c6288850f005e46c2298c1eb048614c289ec073015e023a875c2471ee14206069811b01d9089e0fa822688ff1824285850d08fe191a835c50d0a2207ac0e64a4d92520504526500b80621444287808101ae00927d2c1471f493f260f781cc9f0f3cb44f789cb06062412796cf2d060a0bfc5334f2d92da0c044944caf995e2ca26facdf507120e1c5c04df5a0162e3a6ddc50b0a1e3e1a5c3cb870a562d2a657cb1f0a562cca5a1cb43173d2df62cc861d21d6260a5a8c50d0a2241da5a1cb510a562df2593cb9f16f214545a14a5f9ebe132c84048e58c2a2d4a43bc5870aea089a3ffc1fb0c12142c2868f430ffe21a2432c86502c2055c56f486f8b0e15d413c822690d315f42ba85f0830b08d40c241cb83de072a432cf2d15c1217e1bd909e90bb1824324485989960d6a42acb27163918ae315852e8ec700ac0ef8f108ec30e741e947518a16143429ec06500c6156a24fc5d716b111fe324839d1bb511b62bd85830bd9101e2d585490a490dc6255864480af155c2ac806c802f015c42f8017008a00fc1ff84f31b8d054e0828cae80af005c250837110b2015c42a8045008233546dd846d10ba39cc74e875f02a50dc642e84a1002e18d424f84351bea1f320a9c045007e138420483fe80af005c022803f09420ffc1d38409080e13842e785cb0ebe239443b40178942054c42f875110de217429e885514ae005c2e78a5f10ed005e250815310be1d44437885d0a7a21540228043002a004c02b8017007e39843b1876109c21024205840110d221943cd8e9d1cfe216426c847f06e221dc760892290cb260c432855123851d8e73c86911ce617e474b453d808a00fc1d38ebb10d216548358401081213843b187610e4a39e4348865f0bf23f2429e506b9d7621a42ca85b30b9e172c43b89231cf63b043d687b30d221a4c33284e302b21f3229ecebb10d20114021803f080210242ec8543073e14f489e886491cb23944914a5f8b6617143398a5f10d11d4642e906b10d2054c42f84a1095621642d6885508161d4473f4ebb8b8a011401f83a71d7544f62a289229f03172431b913c82a713bc27384a109a6216442e843702a6248c2e586332279054e3158015002600fc02084d702a6217443b8c270b76471472e8e810f5e3b647c051c582ea05c464c51c38b8a15e41ef85ea871f0e3c1cc83fc9d5b0c9426b8eaca16b00cc85a51c183da072224fc041008a127a719c60d1c6546fe13282289b2344842d585491b2146f61a18a3e847f08fc04243a387461322899c0990b4a01f286cc04521b10db61d3834f06d9098e0f182629c0f44cc7034fad9e0a129a2e8c3250ba119d62df867497d30c3c7d647b582c22fa210ac0a11ee208522b4c16f18710bb621b87b50bde0bb43d685691cb90e361c68374a2cf18b48b34e5785fe050c72b46678cce0baa6efced30f4e19921dbc59d076d19d633a91bd0bf6377a8dece5d0bee19d28ddc3111e7546e62ca8660a36f165476445d1840e17428dad021039207b415651b3997a05cc61b45679d3a373426384c50ace17f472e4ed18b3a036a2e8c5d11da146c603d80249c23082c70851ad986a32dc0b98d1ea02f065c80b90088dab00ec36a4183828e060c30184c4935716944d5500f8ae60ff2727c599201e260a721ce431c9d46ae6d18d3302ca2fea8c7cdcd1d2110ae0ef842a9f073a747c151899f6e148a8b9c4a10a054036061901a9f0b19e433b856920193dfe2d28279231117fe181813f1f0a17fc7bf5107827a44a27e3c5b70cf13dee32a8287020a18bc7bd4e4b8c52392a336ce9d1bee19b27b6c5d10d053b5e08b8f149d03441c3bf4e6f896e1922530c5c30c6228f252fc40b1ba5291e1c783749247248c5234a5d8c6a192a518d18f09c1271e13c91549247271c5188a9f1245295e2ce85fd0bee3a047394a4f9cc23f1c33b8e7d0bfa39ca491c92309a245ca51ec59f0aa242ec7a78f6d0bd63b5c32349c7a362271c49181411462293c2d68a5f0eca28f45308e6f1cfa3a743d2875f2356260c77085f714ae46b47558a5c947b0b6c5188a4f1fb63d242508a3d086e37d28d8c923028216b452f8fb50f363a7488c84c514c210dc8d94f038eca39bc56886791cfa17dc2ae8f02a353) (ReplayFast.packedGroup 6 0x373455688891d2220ec898878091131e042db850f0ffa46bc40148098ffa3a4441d47818a1e2b5440485bf0f0200c401a872b113646bc45648298c322d4a3fdc50f006200d4313872b0ff91e06287802f006614dc41488890ff6206c45d83150f0122ee54188830b32143c3fd802f00663b243c0c78110a522260178035033920a629b8033111220a46f485b11176166456b850f10120c6c4224ad78a1e202476488670416426a33ac2010ce92b562d28b9295a70a0c4324acf9d562b26729904e937b16dc18e89bc958f37dc6e683171f092b162db85da8cd316843344ac3806a00cc7c44abd807243fa55dc6330a96191255ac61d1d2d2ace2508644955b00c401a844109521182555c0391d6d2a0e01980350b3e149a434c3a707b121962838f068dbb11ac36e41839d8e15bc0c148558b3a3d523ebc17919491cbe30c84628da718642304537806200cc7904531975e31840ab8c5a8a1f0994895438b871641f212fc23504bd13062eb83870981113e227861a880b260c490404f8c52241a004c869009e1f5c004438d802a03ea004c8690146473400480110692185422e4009953e013c00481c787921342027c009009e00441a485850aea0f4485b8b8301562b5a027c04f10d2028c00883490c2a11840e1c13709ea064a027c8690012070c2ba858500220d24051804f003202641e8812f0996064a027c12f0c2e013c07d81c7043a0ab20e1c8690012070c0278331038f424c56980ab16a9070e84388690012028c2c3801906621eaa027c02f0a22143c7ee4009958e14dc5558009015e070c59080a3009b0e54025cf19002100263698aab20fe0e3456380a50386028c00883490a16143434b8aad001241ac1988af3159e2cb45998b1f195e2ca4160846b164a2a0c12388551ee2421c432893e80132ab456380a5038600242988331159d002655686d30d2e2aac83f838d0386012c027804d00222acc1988b2d163e32bc594833d08d60d94202872f0012071a559caad03860cc45794aad8da61a5c55591da8da71b4c5634aab8a6e028c8e6886983862cd229bcac7038614dc36984f909e62cba369c0b1171114de30486150a6e134c24c4537958e070c29b86d3155621a457984f715fd2aae59684f7171521a626e80af014a070c025804f00221f5c5678b2116521a5c298833d08d632bc1b287270e8a128a3ebc4f7172d1b4e56380b103862cac5c184eb170914de56380a501620e3456a83f717090e56097819286b704bc85541c3838602b40538aab21160fac56141c386b602d405183951c6200fc03c853116ca2d2c0e18537161e1b040b88b708a6f087459e853721462b9a0e1c0b5072a0d6c10e8b3d1c6214c45a58197007e00bc03c8e6d019e012c02680a30da61b64359886915f6070c3eb82bd16e20cac5ae486996ca00bc8d891c715ca2b9c14f80ec8faf013405182c103850e560538adb072a43e41f58b948e9318a414382ec872b01e41f583948d83091c050439586b6028c1ca8b168d2f0e6c5cf439582e202841238b7286c70cf41b1435b81662d62008cb79002211545cb410b8166063202ac37b1d69014607986af217100460088b790a16143c5cb8dbb00a20e5c1ad845b07620f3434b81f9021601548eb8ae902c22af2085cb79172e36ec02883970a1600440c48b910a1e42441ca854302151a5e5bc8051072e2e5c6dd850b0a1a21744348f428217254c727895880ab2aec0b08ae680a3476c02a8051171e076c5a88b4c80a301548ed86c100aa042c0ed869723b62de45cb8dbb00221d245a584df00a11d265a891da80a301440268b5115c62ad459c9083052a433a085c69700aa014402691db16f22e5c6dd801116ae2bb40859083052a2db40b18749219a2b123a5c0bd21d51d268ed80550d83042c10e8b5116891a5e02a91db210e042e5a88b3880ab2de45cb845b00aa2ba400890a123b6042c5a48b79172e36ec5c080b51bea432458886971f2e2af234bc05500222de45cb8dbb1bea42845748b81016a476c0858b4900521a5c35787490d822bf40678f648217042c0088b79172e36ec02a8b81016a476c1658df50a16143c1c5835b08b6132c1d883cd21422ba42088abd155a058439c87d715e1042e5bc8b971b7600440c48b9080ab2de45cb8dbb00222e1c008810b09be476c5bc8b971b7637d45c68b4902461d2c01480550e622dec252474b8022042c5bc8b971b76116c842410ba3b62de45cb8dbb1bea2e34008874b07622acc0858b4902460b2c5568ee882172e5c5bc8dbb1bea476c5c6850f0a161d2c1d8845b15660d6c0348065169200440918f97216e026400c8ac9005243242998b0d08ce11ac0858aee95932b7c0b78ac895672de46dd80111c6242dc845474b972e2de46dd8df523b62e343a54aad805200ac0138ab315592d265a88b488e9700440918b791b761d2c7738b7b08223eb439c4b7b88ce00440918b791b762dec01e846b15f604ac7e88b0f2192116c57350c982aa4772773cb791b7600445c3c0a31c62422c03c90c88e97048c25187450e4e1d2c05a80b31c622dec5aa83670a622e1a3a5c4a30e963b9c0018b7a971b2de45cb8dbb0022142c286850f07161a2c1ad846708b60ec41e684cb171a422c8ef4b8d972e2de4285850f07160d6c1e6845b1b7600445c684df210a476455d51df8246))) (q (ReplayFast.packedGroup 6 0x1884151467b8cf6398c46a467b901619ec3d88ecd10963b1488685431d62232a33dc67b0636212a3ffc28305451f76015802d16f91d4e015802d0a8a146a264c4c9153e23122d3cf7d0e6506d62d5820b225206dc6f69054806309e40188551036a17cc45688cd05be1932264c027005a169c26488850b3a1ffc45444c98992431c46145a79152009c01685a7110a16741d083b90e663a743a987dc900f187428e4753860a0c0c4138923225204f426345a78992230c2e2802d00221f741818e85124513262d38885099222a22d3c5d50ea6248c2d388a88ea700b4008865b0ea63c7c40347538ea61ec41d3802d002239942e788c91d2221023a9c9c90c3a1d4c45c49c98ede0e9c2ca802d002200ac28e88b90b52216c4038e271bda173c41388c90fba0c14420831b1fa51d4e30f8ded104d13262ea85a712461654013802d07420ee439987371d3a1e8c74b85f90c3e132488388268b4f230c2ca87531bbe169a3a9c3030fb9169e2d3880711861654013802d0ea622143ffc3a10cca39a41dc4753805a004478f86590ea623222d3c5a710811a8614d86a0805f00bc3ff4057805e015a4bcc02f21b125de0178a6091af00bc51e427f805e09fa468c02f1efd109e0178426919b00bc78548bf805e43ca45dc02f21e91d660178758916f00bc55748b5805e3d1a458c02f12f109ae017826a915f00bc7a94847805e211a456c02f17910ebe01783ae875300bc1d44443805e110a453c02f1cd9228e0178e1a804b00bc012406d805e01b244fc65b0299226e08c90a6912b16fc4334891865e0cb44488de51f220ad4306828d1f9e191c09b81f50aae169444a800f029122560178059018200744bc489181ae052c197807b0b4a035c80c822a911b18548c580108e8719643a148898c2a182c3089162910700bc1cc8ed490ff37ec0bf8177194d015601e805490f70c6445747ed8fda4082287c0ad0a1d21ce01e8dda85db189c176486d8c3238ca36ac02b0da9219e3138e8090c716948c148218c3a208240dc58b1035216e32d8ad890af04a40c94853825242aa426c1d5202d2116186916681db044c07647db81a61f6a1b1c37906c520ee0aa90808d830a241564447817a1b021d1c43d07450db6223836c8feb11043fa483580723352419c279222d20be1898a209053193c8774825810e052a410c64f1f6520763298df8903715ec7bb481788ce40b23c5c61f0f152056017839d03f23bea076c0d101d9204e06b8ebc80ab02d402a42e58d223774142904d0ac60b92406c3031f2520260178359088a110c1d4809507b1200e669817918911ff60b78c0e8bfb051c6858f631f8217f23fdc4410956117a375c5730af2100212fc1d70dd6097a3fac045008212ac31a849a8207312c0818cd487f3105c77c83ff07f240ca3f8ce5322611fb6706854b22091fa61fd83f30b1d1f6e0ae8b408f4f12047b74491825604240868491207917f618b85fd0c063ec433b478582be44f23c0c02f1c01071601790be801b00ec00681c48d47164c2ca8a1c8d2b110431a8b7e8a6f11140a543718c6a0dc2282c2650a0a093c34e90f68a4b31f40b08bee8a1f055c3518d1888e31c447698e7d0f4e13242b086648337066c0dc42b3805e01b43ac81f90c8d00d601780cb155e1d6432340318b3e1544292402f8a6e00bc2878471102600c44398201153e235c1598301050a2b5446885950fd200d48264031805e2b5423888d1153e235c2ca82b30c3e143c40985b90d2a00c445b878111223a5c2058784806300c4895470d8b2a454a2b5c5950a2b0c34764447185662b542388f9b06161454191884510ce27241808fa51159145623882b30c3e3e6c28a859506163b2430f864f06460d0c41a885710b60a0c31784371fe91456185850f06460d0c3f887f50ffa200c31784370ad511c62e79113153e143c40682b306160c8c426886d050618c410083431162227c21b87930c5e041451084710e190ace28a881d0566143c3f6802f1066173c3418821064610dc40a8fa3102d1456017834310650ace0178631106500d63cd8df7116a0baa019c5a10b8617b2018c031006a2d4c25b8619092a0cac72c402f953e00c40198f21056620bc28a8031006600bc4048c68805f0acc56a8ac3117e188446685930d2a14543ed85bf005e00cc42686291d221fec3d8886d0ede1c943c0851d0bbe2f541d9888c9013206c28a87db056600cc14d88090656213418d8d4490371a5428a80331a7d145634a82b3006200cc79182b315aa233456188bf0b2600c401a881b0f062b1428a8c83053e365a40dc2b30fb6463c4264809806200cc6a0829f18ed1fee14290148fb70acc2878a9f101919d618086748f0300bc019820b1c5919d618a867485671f6c159879b1b9a1e043fd8eaa8fb70acc3cd8dcd0f0244c4748883b006200d439542b385661e042ca8033209e260c30f88091bd220943ed8f2b12ee218a404c03511063e2c40d47cfa09e17dc75542b385661e042db87cf2262143c01880350e5620223e7c40b0b2a1ec439285df0d2b096489542b385661e042db8031006a1cac44a91af11450ace7978aad05661e042ca85b709961f3c43f887b1cf6189c34a8143060a214c795881a856722243c085b7056646bc827861d1586229a159caad006200d474b861f103a20a415948898f36) (q (ReplayFast.packedGroup 6 0xd82140c289120e0d0c48d8105051a043c4438289120e18bc48e84370cba0a044108cd3124237b426848878c1a392239ac735110e0c5c445c30f122d221e39a8885061618347b6488586260c3c46d4735851218344838319063a12143bc89288673135c7f7427d8e6a10bc21888ad0f0209f419c4881895e3c6a43ec3a91cc91d260a3874890f304d406481c490d7081c28585ab0b1d21867388e9090a3035c7ff4521822e034414d80f0800f001c0474411808a0e4442c43cd879a406a1a6c381069a10421a0c199048a010c1cb852122fe0ea41a041efa04207bc2fa47d782de1f5a149c01b05250c36186891681fb03f4613816d02e63062425c155192521060a08894907f125423044a7870a129a41ec4df191120e605e806c9063319c62f816d18ad20b67cd84da904f209c48f81411489209e09f8147128d208e68f8d8b09be361a40fcbfd1a1a056c646429380320a4a024c4d30091206602181ef00d9204664981551a7506c622b81b0892f125c7a5480b817a0cda1b4c63506e60da47b547f9864205323b4c423083a01b224bc635092e1fe432283731e851bb63768bcb1a42059c63146ed8ed2058c376471b8e363702403c31b090920162758da8900318d48d247ff99de34242eb8d128ff318d48a886448fbb0c7418f896e8f770c4c18f89f68f73265418e897e858718a416147b793e20a0c4e044c389860e8426281411231092e12583e10b1d1ed618f89708f3310a477e47718c3e0c0472547698f6a31e23a9c317028e3c0a25fc191031e1d4c02b84bf09f209fa3a9c191031e22d402b842f20dd1cd6218842f0f0219342f483388e67332c8028d308e5b0a1c5f481470bde1bda37ac4e50f3a1992379c61b08ba0d2400846f18742102c0a0818b1db6131a376cc6302ca2ec2355c1c903da07bc323469f8f023d2233dc0691f29194666583b3177918ae0fa81fb056118862128273013e1bac2f846078c3a3a2a289c59d0a2639fa2fbcac9226116862d085c30bd517d6156828b0391174e0688b408aab01f486d42e586020b92296d0c507661aaa215c1e7085513060f284c08a3b084419082548a372a7c28d42e78c060b9a28dc7b31f8e1e9428e852d0aaa19dc33c85f70aba197c28d8a248aab1ecc7f1452d8f661daa28ec7b30ed61ecc33c87b30f4a157428e8fc50ced14763d98e891445146e7658a0a83d307a489c44c9873610ca15fc635095e3d3a151c599100d09ae25b820f8c621922018cbbd17f611ac5fb402b89922a7c015803111aa3824318880b096e3f6c3228649105a150c165884b06321472018c4b70061011e0828e8d1bfd00c62648a9f00560afc45e8031113a16ec312820f008e1932107c031113a150c2a98555041e212c2dd87b9063a37fc3d88ecd0f223b140dd880b04d6063c8cc426b8ba601b41358423013e094c2c68dd4841f16ec312804785960b6c416884b05060c740828f091bfd00c62dd84af0c6a39447798649105a150c165884b063a3fcc14186250df20b1407e84411bb100ae15f80470062083c07f88c10b2a214415184b70c9a00ac37887370a350a8e14190431061083e018820f1cc62302107ce630aaa154c2a18595099212dc10788110a36214489b8734841f083c399851a805700ac01482cb05b620c430f82a2841f1bd46fb820f0a59146e74f88b30a36223a107c5d30f76132416582db05be22bc3c0883110a209ac211809f050618b4280820f09a60c2c7e188a08a5b192430688511b9e21c440687e68a3b0a0c76740319cc623043dd8031119d080e12c8e66809312bc31a86450c92154c2aa82df009201142fa88a2809318d42578202808f132415f8047096e3c3c3128e9f00921474296837110f239dc44c452d9e1e3a7c024851d0a86154c29688990f6e134c7a487810beb22bc799452d8b76189475587b10f323b3443c852d09a60d7434a451d805600b444984d306e2351c2908db68093012441e887d115644c43d887af1d9a1bbc28e864d0a863b1440085f522be207a2fac7ad0d223b443ea451d805600a416582db0bea207a024c4370a3a189432785091072012440c861f050644bc34f87af0dda3aac3108551110d012616d864d0a86154444391310f623b34762915f0ff1011e2dd802d002220fc25b8dff114a1ec43d68ecd1cf2011c30f882305b639447e7864d112e181c2a18e7f1d8a220478f8804808f18942dd883f096e37fc3d68e790f5e3b6437c88a509ba0124023862b06ba19ec2698897086e0c7408289a70ca20a1c141886110461d347db82c70382201233dc8a5096e1a5444b8e7f1ed22202315c5bb0c4a00ac01486ef0eee14b42a1864d05960b6c3ff88228c4300ac01484b7073e193416582db103217d630f87fe8b4f187c2fa459b84b20cea28ec59d074210dc2d3851a857f19ec26487dd057d146e013802d1fed0afe54f82bf0c5a212a15fc59b153e00ac016884b0a3a188441682db1ca212dc8d4864d113a23542a185bb0a361da43b88dcd0e5a1bcc3158ec5057e202a28ec4b70b3600b4015851d0ee21bcc3a987690e5a373432685431d8a202c70488d50b760afc3c84753805600a416582db0ffe20b233dc4c9153e1f74445884b0cf6382446a91751196164c3a987690e5a189472687710de637342dd82bf9cba00ac01482bf06220ae44358fb7105a) (ReplayFast.packedGroup 6 0x16162c2857d08052db611a8bd895b7334c6d7817b1a1d28860588a2088c72db456d900e888701140128443067e118a5b6cadb0452160c1fe45d79a72346c2eb8d2e96cb31c464885d7190d2d766b28da70bae36725acc2f106512c5e0148f3895ff006c0cf87aa95fb385c69d4a539c2e34da522cd3717fe055c68749e585b60cea4b7c0d31939149e0d78526918b294c17f89e4917705344e4424b84960212447c0af016235ba292c5251a4919463288cc6907316542cb8934903305940b18bb28faf046c0908c768f87343c647815b17fd005e00b81008f7f1f5c522888e8ec3289c0a6456b836a414c360453da3663492116d08704590f664628d3c879f32cc0ba8d6887970af46ae436f814e02b45d442b58b562bfa153c16117bd03f61478024802f005c3188e5b1f31022e4b78d30802f135c00b407d9a3e329c15e8d1680bb05540b18d00802f3e6c33e80fd074e173c32c85d5002e115c15a83e307d6106c04583cb06de03dc5cb8afd08b212f425d82a700fa191c02e80430ec101f681b807d04120d1a1b7c65908ae12f45cb873e8117115c22c84bd09760f3c1ec857b0b521cfc1538e37089e022c323828b068e206402e8760856b115c22c9046802f12f407e83a70b9e19641b7841b0326005c16d82b4802f12f407e836f0836064c25d8f9b0cfa16b4191853d1c1220e416e87810f7e1f0c2b5801690730cec01a80170f8a1f042b5c7e50ad61f1a29ec53107922ce215acde5056a2c5c19d436f81fa0dbc7b78e0910720e9c22640e7807e40ec03c80e6889b16c4571845507a90dbe25e84bb1f3619f407e83a70b9e19642ea81931f3e0cbc1968059018202ec323844d080214f4709836f16b2432c45d4b59a04a08925abc15b02ba2fba29ece2b0a792d562d8822a969704540908cb69693335c65985d7199523362eb8db2917322e446648878b0215cc06480c1110d2d1616082bd1afd278e6628cb1057232da29ec53d06b2278a443c88713c52cf616d82ac907342744e440fd81fa139c8e2482f886e20ba07ec4b7097612f43188b45167a20b41958f6f01fa20e43234b3d8676190c7b78b3d16492d160c990050176200e4018d0e967b0fac07e4b399a6e36940ac8d0e854f1cfc153844e966b2ccc6718ca702f634a2599cb331a0a05d464e4b3382e23d82595cb2b18e508fe1f9823e965732542eb8c88965305bc61d4b259b7e35d42eb8dc8939327244528a45983a05cc64e48a582de05b460942b3817a0aca434ca4519dd1ff64528d1c81fb21a407e87fd184d153e2a7806c914b31cc0aa8cee911b386468e410b82161bb40b1817502ee3032226c44d08961154452861a889b22342264ad5a21e3d140a583af15a90eae1d38f0c81170eac04543d18aea16141e843d98aea16141ec488788aa40ca1d4c3a9110e0d1a073c6170c2a039a590c8bb055d2c5e30b917e85630a2c158486981fa32621e7c869079d14c62988f28907307e441c4b1191f62564180891e961f41e48e54aef844a47245774b0d80f614da57fc01b037108b62ba858704592bf6285845915de149a57dc2190442163a577c1331c6e408c2274aeda08a0262574c5791d652b9e2b99158889b11341e74ae38b620f5a56fc14710a9088e11190dc95b715e489d4347804a110c1a34ad98c3e46e256bc01b22c922760e981cf113921a61cc886895ab020420148a788fa1502073c0e7114d2b2620183ff075a0dd2557c039155d22e605988b8919b233445c4ac582da05d468148cd816e2332561c08700492abe01e803b19592ab62dc8e42950730cc67781791965298668e8c3302e632ca522cd1d02da32ca51ec87f07a730ec694817319890e2e1cb838b07a51c160f38704944702c405a8bd291bb02d446e452d870214b2510c6b30d4e430a505c0b51add20e601f8838930f0c3c4c3438783660b5c15a42d1857a0b421bfc3871b860dfc6dc4387870e0dec6de49f793ee282c05880ab1741282e5e680a5184927de05680b5014e2e9a4e4cce3185605e4653496f988205cc66548dd814e310245ccc2111ba30c2028c11b00a1042e08588b9180521a6434843291ab3424698816d1995230e08d88c2919b02a461243c5878a42ba465c2e1060d23260688106868b0d14231489b8072226a462ccd702e63132461c11f02263282460c11502463152085c17302ee314a079c11b01e638ec08548bd849a4082382c3890e0922e60ba8c08916b08cc11b8c069167123c08748ad8b46466a455c65909b522a61c0833d0a5922962ba858507a922865e7815f19b90aa6154861a913b227445081e503ae3542450c89d1a92076c6b0489d83b2079c0f18d4c9133354c0eb8d62912f066471e489585360c1a3b1c1210ec5224e0f391428cf713a41e3867a90db07ac0e44709a17a0b3a023c627008d18ee148886c8a6314c40b28708893718ec24d4531978214c23ebc88f0fae05b4608488f99c21f5c614476b9b7e2ffc1d98db48e6b077c0f18d3e85030a241408547953e249a140c2890502247c306840585b639ba140c54705121cd4483828112521dac3d6869122be1012443c34f0049151e1448735120e0a04494876b0f621c9424288871242223c49288930a86151c430892291270a2444390431241223e89690651bda2462443c2890e6a241c1408929104318a42cc83618c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c12643c60f096e3032379c6090c2a185c30784eb09de1bca641c32d05e930162f887508433030c10c9132974330140b38ba098f7053480c8ca298f30e2488142b1a0420ac40e44c1591aa0e1466749e393c60aec62d4bfd822e04846534bb782422eda44ccc15113105de5fe817702e23072635c8511781318662b8173181531467cf832f20722f0e573822515d239540dc4bb7822e04946504b4f8b8a163c1ef85f0968b2d3c5588b2302ce2b82044c08902952bfe87d8ebd05223d62450cbb718c22aaa0aacd57168a331202ec15500ba314463347b593de23b418a897b060a1ed2345caff114205940ac8bc2833b06741d3868b11692f1e63584d0944b2f1c5124c77844a45ac1154c7581762e0a638c5b1083633b422d9146856b03048b44085a132089443580a1056a02125d6c4990391291e5738ae90801126e5d68a4686e70dcc24d4c6b833a116c8a54c6580323d7c2304c63953e318a0e3ca9f038d318e22084ab20e61342630cd7f18b70b046a94bc7978e45f46714bc782b205945e34c599afa347c0b18c7698ab43e4629405d80ba0574671434d9a5a0d346954c538a4a206640c8bd302ce319a1b7c36f18222f4a628c15918bd311e1ac84609833323c687815d1b492ede08b8bb697c72e1c6b48d4f047230ca2bdc57b1e392efe0618be2877f11041df4bad975a057c0b38c58975b2eb40ae8bbe97c7086489241cb8a6a072a2aac0c50aa9230e6bd8cf302be2f8a460c8c111850d3619e834c97db2fb46238cfc976f0aec55548c39186306408c8c4e96cb416c0dc4aff9a462bfc67d4b5d976e327a259c4b316b9175e1c28ee889672d940b185d6896312cc258806c989b15246f3454f8a9a153a5f5c77516452ede6288161176d2bfe0ab8bea8933066457f43bf8926115c24c425f8152097a10cc219077d311e0ad8c7a988304bc39f481d886e207261cc39f1f760eaa476c8ed060a0c0c4b84bff90662b4e88a81b88e27187c567464b8942192a302c71320f50d562a9835486af154c1ab8e1e86eb008c1ba45cd8c5e2b4a2afc1d51dd110a614187a50c3e036c2af860487af10a42d183d684ab173412a4a259a4a2fbc0ab8d0094032ffc6d28167191d17765008a250b2e17721b5c5cb06d615348a04c318c161182404c84713c9101e0db84068fdf18cc20246678f5a1a443f746618b6220222b7c30313850b9e2b18ea68287050c173913487ab19843cd8e9d0286131c262856f0c06199a111c5b104460f52613c60d0c9120a6317882890ab187c42a42ed850a0bb2606c609181930962e3826921752c4e2a188608f1f18bc143878e957f2cbc55f8b1297c32b94591415598fa34940aa8d00902320446884bc1978236925eec4571b4915e66aa90211a850e3e22b8dc684e717141398579071e09fa2bcc5790b0217aa1a3c3af068d2f5630e89fe948f2f8463a815b19e123364668d68868b291c3458344846708cc5ee4ac597aa2b146934c21a38245ea60cc8c11186319260bc0291f1a1f6a60ac1d903c6353a608c36f014a30aa607c27922dd0aa68e482a90449303630b86150de500767c8801d164130266048c0702f63042435c86b040e3bc238dc71b1a751e1668887851aed30260be8c068f0b30046498da91b1e1f6c7fc878497ab2b145ea4c079872340c0bc8cc283372b9c85d819a97f7091c194456997f605c42b44bfb9a0605dc60d4ac597f62b1464d44c9819617a42644c038c7e186a5fecce3185605f46944bfb82e205b46614b11828633f24e2c61f1379231658888c516220c0c18289c48a4f16ac2934bf78b8a447a5f9c1e7205d2f6626d8dc697ab33840bd8ca4979f182c22e419b84f216943c3822b04ae066a5e6c31d062e241a5e5cd3702ca2ffa5e0cd3702c6323a18fc885090a0c7c5e047bb8c4e18a4485474f8e9e1eea4f7cf2d13960c0c4f74bc99f4e24044b4830112491eee7e5809c8e9f0c7404e407786321eea03ac07700ea1d3a4c3c9870f711c16092870497830c6448b4bb39f9e18346f24bb19e5a24124bdcef7063e264a476c8ed12f6264a5d2c5b71be52e8e02b8644841308240124b9f8b4a3a3a5b6cd0318fe056c5f848b58b8a10645cf86568a733444600815b19250ea604a83a8846f38fc29c8e0c846b0ef42f84233846a22d41198237174522d65b68ba4846b22d40ad8235046608dc60a4235982e08d467448b5916a31ac11a8c088907302c11a8c6c88f3120c23c4ad78b864472561cad7003a03745614baf982608d46584ba7873a0e642f94b9fa1e21002139c03f008a0ffa136c26d04e601b23cec18b09c61e747da4b958a92387a5c7cb8f1a750ace01f82b297270aec63b484b90963ca25c7cc9302c230025c6c5951d5d2e2e69a8cd102e6311a18dc30f06361ee25c4cd77170f378c1198237185d2e166408bf302b634125c1cb83170a05ec0be8c12970b30740bf8c9c970730ec66281791a09212e4258d10854f0a9c63946ab83421aaa5bacb1b02da2c0a598cb7516612dfe06e8ffe8e930c443a446218b8e1882587c1131fcd161658785848eb7135c3ad48c982262322460c11b1181097e01d825e806b0e6401a4b7b840e46fa2ffc3170bfd130605b84c096eb2dd40b88b1896f3345c6588173185d2dce18f83170f7123364668dac957f055c55f4b718c5223c223cc3ff08f2) (q (ReplayFast.packedGroup 6 0x403457f8b5d0dda00ec0bf839881b700246ac865b06160c845ac8c2108a2188c31980ff135a39743d68e790a46284c4d1918d01b62a4a07fca29151626d4553810501b70704655408d811a003c22d814d00b90236007850100be023422d80db14e627ec5d989bd0c3e273a06dc45b1766036c3cd8dcd09a606f4182849f01fd06f64f0913113a9036e2ca80db1372260c7ea89db103216ac88a805d041640347ff905501ba438c4408b49020a2752046c05f0b2a05045c681bd1cfa1e9406d8b8d08b602345d989d2811b165422d83490742131c3ab8737077202346294585828231bc525457d92360c0447b45238282143a288c2591dd5143e263877f074229b223fcd591479114e07c813a801f2fdc007434d89ae1402135c1051ab232920dec14120f6131c1d084d314dd05660718e58826341c413e40ff84fa2a046ac8a15020a32f2032c141171900c60a0907a801f017c00784530062196431880ff0aea09aa018c00f08a61374280806500623bcc31a8f490aea227c59b8b1b02da1e7c5814031a0e204c40a689c9166a235485b83f7061600c42db847f0cf214343d6869105ca413c5fd85f913ca342c47c4031829a24dc4a28929006245141d98d06826341c441c81310b6e11fc88a815913922cd46678c1511aa42dc1fb830b14463a8433c852318421ebc3d68aaf0df21a4482785fb069a24e43ea890d1eea3afc09181bc869b1eb434889831446032c3b2892b069a00c4091850e82b341c409e80d71ffe39ec49c892d0a222432098c96d126e25144a88e8b0c3e18744828f8b12c10196007845300ca3bcc31a8f49026215a40a68575166e2c6c0ac8b6e8aeb00240988e29180515a6004865b144e1cfa2afc31d0282219a032c00f20e201940a689c9216e2892032c00f20e213742af80d7221e3ffc75e80650c9a1924319802b1f9200dc4fb808b235a2de45db81d90bae46aa2afd0710012196c4e4903b1449144608286508a1b247448c91af1235142e4b68937128a25445d885a7120911fe4a780cd926a46bc4a1400f801211fc2808b530c1619143088e6f092207ec22284dd094e053488785371ffe3af44fb8a3d06560c8416f8a61019a148c610800f0906096c5d783771579129e46088d5199e129c3a386af106203bc813896e88ff14045a9860b0c2239bc116844508fe3ffc629449fa0021e6c6e68eab226218a44fc80cb140911fe29890b7139110463388b7287a308bc425415799362eec0ab8ca487332e84611438d989e059c5da42d185a215a4670817d18510b462b48d2684fb14c485b827c8567222c494422fa16e08bc3df427d939208be08686df021d08b6004849082ef0c2c0bb4229827a3022113c4bf04f9049e8b8812684073a648a041f7812e31c209cc08d1821042e1439192805f045c01740cb9cc2295c755403b8312042a01ac163112900be0ec82d08023032c1cc8758801304e4004802f09f2004402d8059032500be008803f0b0a04e2008c011001204e409b803b01920e6403685750c12161c01a82270c8d00465cb813900121824008802f102a191a017c139001213d400881370c1215f42ba86470be21d440c9401180120cc4321857d0aea17ac01780110692142c24f895f05b6420c59341398c12192401dc009066200ea025c05b0719002602580090c2e04e4156821d0b0e271c23f41398096002423f909510dd002602585110a1a41dc0fb80090c8604e401786090406032c01a89790451080e004804b0272182410182b30b0908a62868b430fbd080e25d800880970cec01dc2db210621da004c85d172e012c004803b210e18242c385750c8a1a5c114403b845e006416d8f5e80130024116804a8013012c0048b910c1219142e88543210e04c4017850b0a1a2a7c4ac89530fb2255430e8ba312ae16d410188768013217400486090a1615d428686451dc61a5c7938f428013182432488e507a2137416d9087002200b428685110926002420890770076183c5968b1d0abe2c7a307c02f002200b40c68f110d9e3c1478b8b3f03aa2d322e8c57d0aea030c6024411a3aa2b821e8c01107020e0c5c0402f805e0f4409b86f314a21bcc01783d123a647221e8c3d10c2a00ba1e8c3d1168a2ac487c8b69165e058c57543d1805e182420886470c1e0f4416d85d087a30f44307cb9b08220dc45a286090822191c017860f005e1bcc0a684db1d0642742c2460f8b0a183c83080e68c2b115c5cb4411973600bc20883d108ae2afc80585848ba3115c46f43d1805e00441a4845707a242dc2c24411968a00bc3218f49005e1bcc304857d09b61614341909d049a1742026c1f5055900be3048649005e1824324804b009a019616d8b5e809b21743ba860f181a012c09886090c8a01345c88a9f210e1bcc008802d069218542c3861716a20b6c2498f5f18ca002400a82fb0f562314061884716462d9c57c8b3b168e10441bb8b6303aa226a026c3c9018a42240e2402f809a019402c80c9005e3d42026c04d0de71bcc5cd4ae1965a0464579403b807600e457b46f38de6139c64346f38c12192447281310de63f3c54c48e580220d2447246f38b0e1bcc30b82fa8de718243798b9709ce1924025908710ee030c7e78a5e8f5715f42c385750be21d443d54ab197c22b94582815d15c11bce379814d0eeb1dd45f58ab102be) (ReplayFast.packedGroup 6 0x38540d082030392072c1ae81ed0c9611ca266c5c91b2112a646d81050c5e1214283860111ce07f4890835d037611d437f8be8892309e43c390f70acd114e81085f487f30b6c77643e1970e35a2023c3a7082e132c0238ae283a30c8c19c404788a615cc2bf85830996105c8918353069e011c265841707f213ec2548490808f0f8424284cb082e114c89183490b9616cc84e875b0b5a0f5c74f84d3099a44540e889a3136a266c4c28141086e1b2c023818922e5074627481d1133e01944d444e9934226cc4cc855f013907460e884cb0b321874727865f16fa36946ae85450f360c1442689af1b9a357a229d09d0eb616b41f08e9f074e449c2698453099b26344c78993132a2f544c543d789960e9c27483d687c30f8417084cb082e0e9c2d689a3028e2b8c0a6909d0eb626d44bd84cc89d3132c1d385a30b8a3aec79390690186439425c818f0f310f861f082e1099605340a38d0e899b0ca468243e18996105c1d383e10eb6427457143e1934a3a7c4cf861d0b3213344d085c5074e132c1eb909d224e134c17083e0899b16dc2ff88e287c305341f089a50f2a238a1f0c3c311de23843a488da87870c0c5884209841a08221ddc3c307760d321e8c14d1a220e668a28a4c84a715ec129438d89ce00ea186c1ed04a103e607c8afc81e703cc477830d125103ce0798907062a236a03bc077130d0da625b803a84d716941ea422fa2ee14441f08e2e829f04f45c640cd845a192201dc4cd0075023662a805c8077398c01d40518076003c2748343082e023201dc0cd0076253c007805109d20da2028c00f0076033453f84e9142604140a784cb00a1053e08290f91ab209ac5dd8165197503e67b88102819b003c210800f09d2053c265822f019a00ec0078939129a1fc44a6904b01f223e2117c0cd007625420abcdcd0263357c898890a819b003c274808d811a43e46ac81030102052c06b8b8e811b04c457e4051845e0f4483881568077003c21084cb00a200ec4b6800f09d2053c4b485b7019900ee0078417011a014400784e900760da6210814f8d2a3d24024836880770e6421087bb071a00ec16e82df0ed100ee32683350a860c2c01d8925141225040a3814e8733053449481471a210236028800f09d210841dc8423083a02343c0864d0c921eec2a186330076258c4998941122616ec6e58e7e811b03e40464051899601441cc400980121c7a10cc009043115560048554833b00240ce460b80122d3a304c009177d17c60048c408447002411145eb801222d22f1c00915f517760048b9e8bb700245614235801208d22e8c0092249092e004824a8b6b00243b0423f801208fa2d5c00910f90d0600483408b4f00243f4459b8012216a2c7c00922fd161e0048742889f00242274567801244ca2b2c009234515760048e84810f0024043452380123c7a288c0092221143e0048a268a1b0024394450b80121cfa124c0090491140600485e2894f0024836449f801240f224ec00920751246004903e88ef002431e43bd80120ef2237c0091c6d114e0048e6488a3002470e4429801211da1eac0091c4d0f4e0048824869b00242c7413b8012186a028c34d001e04ec204841d0842108c3c0869f0c92193431186330a8601440a0850f0eae39f439287b31bfe397428885dc82770d3453d800f083a108c0a083a10f021924514864d0c66150c2638aa70eae3b34762813a869b132c1a643b98012196c24e434d869a0e6600784e9234d0e3616d864d07362024093845281f30b6c07c864c869b003c20e84230d3e003c2118421083a05041a68b8d013a0c743c085670c9a39bc3cd80f90c660e345358ed113ad0e3621b88670aba15942dd882913cd0d36211841d0f02193473785430c4618cc07c834d13b229bc5068a851da21e8c7668ec51fd626721a6c141086e41ec3ab8e7d1d9a1e941a68a031da226fa1a6c653085227a47628feb12f903e65d989e501f222da007c4cb001d09f60a08fe4837b07045bc413b9fd626d207fc30307a9036e13c8bff05ba0cea028c5b70b762a8a01dc5950b6e3aac3d887250b36176a007c34d001d00862ca859d1265003e78d8021001e116c01d805101b6250c493894f0e92245206dc00f007600845fb80da81e70c4440340db88b601445d980db0b6e127c28683010afa23d48d788f881b7244c4a0894d0e922492028cbb30a150086280803b001e134c22d805109ba002432d84a7234612440878ea100d2018466f8c2700420a9440d82fa811b1cf44a2896d126e254448b89050c5e10dc73f861f05061d548978ed910ca259c237896080a31404028800f007613742698bf700be02346ac833715fe28f2046c0090cb6116c17884511ab22304887808d05ba18fc195888d16562d245e19027216e1abc45c90b8811b193419d813b072e211a028ce75001e00ec26e8009052a196c22d8f911f6e12446f7831f215e014487d832b07a501462f9805f111a2cac0798a0b00a100ee28084d717ee003c04685010076116c269814d04f900ee280803b08b6017201dc4d308b62ecc887805f1ab2036c07f8337201a2bfc376803b073205fc1c640ff8012356432d830b06422d6461084510c4618cc07f8a2915162a9c7ad89b481ff16dc72e87af0f5a1be473c852314fe284c4d189df15260a0c43d40db88b6356488780db066e))) (q (ReplayFast.packedGroup 6 0x6025800118160104609802f0086129c4648117185e07643844001827200bc0218041094e30bc0ec8c13022e011461f8059002600dc04c81e107620a9c35f8723020e000400586990696046461e8c2b21aa2372153c04b008601042538c2f03b2304c08b8dfc8273012c0218041094e30bc0ec8c13008a30fc00980371752009c0f081391dae02bc00e832f186e1f1c0af8159183904e6013804b008601042538c2f03b2304c08b803702723c520f0c37906fa30f422c8c448097012c153402f805e0784153cc0b053630da0f0c02f00970a54025402f808601046098045187e11ac6228c2f005e1c043578b0f1816115c624411b83b20af45554119825e03040c984cb1891035624e8a24803b007468e81e11966046c06a8a8319de05ec6b4832d1ac6045c6bb80bb00722d6c1ca91cd093a0fac6b38c731ae62f7c6b7888f053600a438283851af2305c44c8735049a066479a40d59aee35d400e8d1d03c232cc06a8c730226443c08d8f9f029a04646b682a7019243e48e883eb22d22f7c6b98c331ac63e44052837d053a2d9469f42a7803a34740f08cb301aa31cc089811b029a04646b68b5b1ade0dec15380bb093a0fcc424916917be0fec1908fb71ac6223c14e886b1a7d0a9e00e8d1d03c232cc0a68b5b186605fc6b4908d05e2065a06ac1191ada007468e81e11966452422d84571ade35ac6b980d50db904666ba801d1a3a078465983f7186605fc6b4811b211a1fe47cf910f08ce11f424684891ace383c6b980931ac6072408c8c731a9e226414d82bd0e1223220e5c391039614d41ba41e1a1d233bc3cf8c730252062408d8d6703c21d9c6b1811d0fb61ab43938109200a007c2338d77091e12046b68d73007a0df47cf81930146305c1b390d1113107861998b5b045a35da0edc22515ce2ba443541719f5a1b3a08dc11b003a347208dcd7709d635d206ac3b107663aa45ef40938b6a468200ec18916b603544348a61003a127440982a6803b0354659818910d229846bb881318e603441e783eb1ade05c42738039003a35e40499196803b03540c4886914c2204c639801d031203545308cb31aee0fac6b784e70236409c35786cd031a137c3218d72812707840ed8d3f117a353a00ec0d50312298427e84e91ac6062406a886914c213f46598d7707d635bc0b8808109ce00fc01c811b09be135c6b98bdf1aea115c639801d1ace174c35986a720563ad469f889903ce06646bc90e3012635aa27ecb5b004e12745ef44e981aa32cc6bb818914c2139c08d8d6307d635bc0b880390ec634fc1e78f11117a22620b8c37b07ee35b206acd7701aa06247b2833a81ab13a46b981890032033c06a80dd0ffa33bc0b78171186635a427383eb07ee35bc6b684df007a13f4830810d18e635cc03080a1049a226485644fd9ae60e1406a8c73019e119c55c44e98f4e35da273c0b507d635ba08dc115023632cc3cf8c7289af2d6c24e429d81a240ac14e919c82b3052c0ac814c83f707ec45144d5907a322a045c1890116137c8a744cd862218a438542bf8322063c036427b886209ea06dcef3153e133415f87f5097e394406d44cd895e1fd426a83d7085a12fc00784310bd217942f082270652174412591870fda2dea254c0411391003e0078502894f30bc15e8c12893f0a1c1008af50bf2051c33681bf0f361c4432f8e7d0ac23b1a245c49f1c71114e1a184d708a5121631886491e92005a229c017059106f60de832b0c62191c324839d1e9a211a1f7c6810b92229a164c03b09fd08ee1f7858e83d707ac2294221844218220dec32506460cbc020803f00863e0411d89230fee06f441b423b86560c94197830b090a08ec54f884f06061f1a11dc2871f02010c01f8a9f0916231c407862d038216f4100823b0dc61b8437c8ddd059206fc8b08179183d122e181800d060618c4100848b0c5a07042de823b0dc61ddc29785430c8d122e7c087de890b0104197803f0a7906c623781b088e70dec1d9848b06c510ee27584e700a108ee19a833b061608ea21ccbd1178a05c45f844058c6a136a1e1c49f021d075600b8fda83a307540e885af14d907460ea83c314de18c4202843914d616540e88a2b139a0f0c53781d522a63ab44cb443988722732117c325045d10e61e18a6f0b860744515828522260c2c534882b125507461e18a6f03a207521e1c1d50786442453543c393f224ac6af87ad1cf244645344205807613f20eac92b153e29b453484d103aa28ac0a683c283ab0754101c323105a1a1a0eaca9f09a22f620d0c31706022b1c172879b0f5a37820cbc635094d05162a18c0e81c31b94471800d11de121407089ff11c20514180906711b1051600688ef01c2121472588da801b0d0c46d88e1090a221400688e90a12051421b88e2828b04143178485050e1954070878d1ef61bdc2508144801b238431888db020a18bc24282870caa03842e484a9034215041ae800d0f1a1cec23a400d81c2121446d888511c21724254862f020a133447381a10a763bd447580170b26080c2a18529050e1ef421c843b001a051616282cb041d003637d86f70ede377428c81d5032e003410281450215080e2a186310c5e0a1c32c865517d21bec37b876f0f1a145c21a834908c215d410741a18b9218c4082862f050e19540dd8be90dee1bf43c68741086a) (q (ReplayFast.packedGroup 6 0x8840da910a828b054c0a280e082a7054c4ad822f8cb208ba0a2c15312b6243c13d891f050e08840a289551dba06f48ae89530c3a0b9449d862f105e251a172c1530686256a0a2c27b123e054c4ad890f028a0d0c49d4145850e0c3c2e18105028a1dea13dc1531c6a256a0a9c27b123e19c40a9427b862e0b84338822104f624ec31386770f621eb43b782e511f63f5c16d827912a60ccc88d832884f718d4216844109563d241b88abb05be150c4aa85651bb1054e4ad890f02a623ec141827b01c20b0e2e387a884f70c74314827b1ef21ebc37c8ebf05863ebc49d4153921e0b6c02190ed1f6e3d24810879f01c224ec26d815304f706ec0e08ef512a909c63d187b10f9d027e2d4809e84432a7c4ac41b787d208820d2cbbd175205cc5e94165836e05944a281a51282170c54f89431c8206f4138857d13ca3f6c8e680c9223d09c648d8165128a2a7c4a181a512823904185890b050e3e9449c41b7834a250454f894302ca251448d81b702ca25140d289410b862a7c4a186590afa09ec1259195072212440d982be836f0ebc8ca893d1272074430e8ade834b2a7c4a1859502ca251400b891b034a03847ed88f70a2a242a0d2ce091289059654f81651282431c4a18165128207440d280e104d2081c2d285c704e210b42aa822a834b069449e861d02ca250448d83150b4a09e4722835f127d06962ce81651282246c2a8859f034a3b9407041a58cea410c47b416582ca23dc48d8a9f12861dc448541659216059449e84072086457c49f854310c203820b2c90b153e250c30e81651f6e010c07081a50eba04c449f87ef1275059654f89430c3a246c82e890a82af3e2c0db897506a241442c5816482632a7c4a1815703a216c4212891b0aba027c48581310b9603843d8893f1d9a44347629057127910963a9893882af1f443e981570816165c2db875f0f06138427285df0bb20e2409180b303ca3fb2129c4f70075089e134820722ad08661e18f6f0f3e40d207ec445052204ea04fc3a70b35011e02b8425013e18845668252802341c47b7888908bd00360088a9f132600344ca84b712fe0ca43dc80fd13223cec02389891cc2263207ec487044e13fa008ca9f132600344ca80fd132200443338fc6833b23b407040fd801a0ca40088a9f132600344ca8db112fe3b0c3d6869101fa260c4c740118f7200361a1819d131218c40088991002e26344c586490b5a00344c9904b05b625c20cec6310022264400b898d1316165c73f8e7d0f4a2a7c7e78993209225c2008c98d131618c41d7898f033a3ac40088219131106764c5819d131226341d7898f153e08663038992833b152c71185cf0cb2168c1d385eb0cae067410c8796801b1e6c74e907b0282003228bcfff0dd9023604a808c8a0704e4865424b981e0e6c88f40bf817e092a27fc3690a0513f66858603062e3ef2245c5c51e7905261908fb704ca141424e81da81fb171426d8635091500ce31a837108823d242ba87fa8023052432385a1002200ca000c00101f90596000816482c700040b142c980020b22007c001001d0afe00082be88a7000422942058002081221dc0010875014600080508077000401d436980020da2008c001002113a6000887889cf00042a744b1800212c226fc00110110d1e0008346875300041d444d78002176a136c00104d912fe0008b20895300042d5448b8002235a244c0010ed1089e0008226890f000425f447d80022ada22cc0010cc1113e0008882884f00048694411800220520e2c00103890f3e000885880af000402b427f800209fa1d7c00112ed0e4600088d0871b00042134375800222fa0fec0011611078600088b6811b0004458406d80023ae202dc001115d01660008846808300041d740258002009201fc00100d900560008780802702345e040019e8a016c02c800103260782000c1fd000213ac00a8013007e01040a588028003004c00a814b00010aae0bf8c9a854f13bc27a8dc6852f113c157420d9ba619ca08dc117023508261059010800300fc020800119aa05e468841fd9e8a078601f84a8829318c432240fd81c603f40a441678c5e20720b2c20d041211bc590416389d60e320b0c41100ed05466948b291a0904e604185a6823302ec1ca411599c233fc0b1816518ba2f143cf849d0f7d03b624584871edd012e2558016808b3e7c5e1404385122cf2017c1290f3e042414682ae80130f7c004867b07d20d32000c001186a01046098059002a004c0178099008a30dc0218c2b022a058c6058c491ebe012c08c4043800230d40218c2f0082304c198832d003a30ec1278b870fe5011661b805b00b200bc00980990b6200040228c3f008630bc0208c13002a03b407d87c518160a7c14b8c2d0dce375c3f283010f9a1f1c0fe82c10fbe30ec2958ecf06420382076c02f000230d40218c2f0082304c00a82950f8e0b0461d832b065a007461580b3022a046460580ed0d6a272438c88cb02a1046614a8001186a011461f8043185e0aac0f086d51859012e1e488dc805f00bc6158ba9000230d40218c2f0082304c02d8015009603ec60581610f8a30dc14f8c2d0dce19ac3f283010f9a416c3e3832b058230ea025c00105b630d2017cba9000230d400a802f18163d7c1558331044900be0008c3500860cc41968c37003a093c0b38b870f81) (ReplayFast.packedGroup 6 0x28400d80910d1e1c9c0e480d306cd02460b8809082b703bc0498c7d007a32f40ba80d1022600e40ad909e82eb074c0488135007d04b6118803d197a024c63e80d1022600a401c83971b5613046b38331048e090c04888a11b2903be01e8cbd012631f40898d9707660b9202ac0531b4600f465e80ef1b5211ac6cd812d07ee0152096c0531b4600f465e846b1b360d4c6d4405580aa03bc2338053007a36a41108c371b4632f42358d9b012631f40898b6f025a35f414e8d4302f205fc6808d95211a280475485b1043638843cb412d807a04b465e40ef80aa00f465e80ef02ea30dc29e812d82fe04b20bac09316de0d2c24e8da901762804275916881df015407780531b4600f465e809318fa044c01480390a6635f40298da3007a32f40498c7d0226128c3a287470d721abc46482cd220103be0298da3007a32f40498c7d01a2044c1c2838307120df419e8d9f1b2e36ac6cd801309d235f407781070d761abc0ba8f31161d05d685783c507822802077c03d197a2dbc15e819f1aa9015602a80ee825b0cb46ca40ef80a6368c01e8cbd012631f4068811316de2ae4077838507060e241be833d0d5a367c6cb8dab1b36147c35c83e51192067c6aa82c1057a36546be80bf09d214f202ac03d197a014c6d1846b1b3636a42338055025a34920b8c1e50662359a096c03d197a0fdc61b817902fe34046ca908d1b4901560c480531b4600f465e846b1b3636a41fb853c80a701540298d25025a137401e8cbd012631f40898029007214f40b68175069634046ca874b003a05c47888053007a0cfc6cf8da90a7a0dec1a0417183ae07746aa88bd1a85014e029805580aa36a205ac2bd02e101560f08d9f007a32f40498c7d022600a405a826100aa04dc4248c371b4a42ac8878f9f018e007422a8d970702072412f8d5480ab098405a81e11b3e00f465e809318fa034408980291a4a14f487d834b003a0fdc0778d9b0d6601540eb81dd0af1098601e8cbd1a020c5468080b503c2367c01e8cbd012631f40688113007205e40bd8c371b2a4274197832d17de2d5c1fb801d1afa02c46cd81e310bd02d601e8cbd016a04dc1a88d0102f209821a8c0b5026e369401e8cbd0ff242ac6ca80bb02fe30da130d1c3186d02d60f08d9f007a14f401e8cbd012631f469280b5046203440898039069603bc35986af02ea1ba43668d95031a091c126801d1aaa075c8cb840d04c10d2e0498b6f093a149219fcda907d6088601e853c83c336a41f5803d23a214f2049c093044105c65668d54812736940b880d72342024c6d4908d18f5024e0b881e117ba3dcc4028171025e08840f08bdd1ee608b44288441032602ec6d48093153e123426886eb228d08b627b8a18844336a40b882211a0205c401e8cbd02f20e5405d8c36844313ac6d241e188b636920b8c03d197a34940b8816d1a0105c601e88130a7904b6056835117dd034e2958d54807b00f46d4405389ea369201ec7a700a600f45f780a501620e42059c3eb1b3d014e0298bef007b00f40598da480a708b46be8da3024a04b40698d01007a04a40298d9b091e0d4c86f9071019e31f41f18d9f05ca0ecc6cb834b0122427a029c12d1a02009c1168d7d1b46034c02988730d4a425a029c12d1a0201cc069822d1afa00f409481e303ce02446b38dab00a607846cf412da1d200f2069c03d0f3e31f46808c1916ae02ce060885280a722a46cb403d807a356469280530f4e0dcc7ab40538166366c0698da306a6014a069c0b31b3604b46808d2502de0fdc61b40b38f4e368c1be80539a4a0fbc1af80531b4502466be81df0165014e692812302e2063201ecd2507de0d7c2338481091e368c6cd8123007a0df43cf8c7d005208b40698bef0122014c29940b3867e350a048cda306fa00f4692812309ba3d5c6d280b307d6106c61b83b1078202446cb86a50e420882059cf5707d602ca20dcd7d18fa00a46d184c91b56079c7f640d38f3e12042478d9b1a4a0d7c0698f5707d6369461b90f902de3402069cc7d1b460df42338ab9019e034c7ff8d0086e734040b78372845b2dbc11643ef816a029c1c8cd9f06e70fac61b435f8f3e01745bf8c5286a70e141f18d9e816730dc6928d7d02de14f46d48d0101ba42a46d18d25003a01c401381e3016622cc6cd88730cdd0d4605a80a71b4a367c8478c36867f35f45b781d903c6079c6aa8d67067e36aa1a5c03d006e0d061fb8d9a867f45e41a0828d01ee0aba19ec37d0706366c19f8d96862b05b469242e594424072110c33d06f20d2a0fcc4bd107d07be1cd841b007d067e19f83e50a3e42940cf83dd0699054e0fc806c828b3e7c74d812921ae3e3a085c2e502a6247c1a880e10402088418a890f02161c3c76681450c720b6c7ed864703de150c1f78ec512a90d461108e95028b05144ab8221002e3f6c18a422182a6247c110814512ae16544ad85b7062a243c8dd82db0f621eb4392869102ae442a18ac8fb044205144ab8153153e231456c879b1bee247c4878fab05cb054c413427b8cb618d4220819709561fec7b980fd0a1e15a42498f5f06b20d4c03383730ab644fa0a9c221028a255c7ce895b02a614fc47d89c5121d054e4878f9d12b618a40a289570b6e08841858e5d0f5a1a440a9904b11f5054e7ce895b028a255c2db890f0c520c2c72e87ad0d22)))) (q (q (ReplayFast.packedGroup 6 0x18d40cb80fd051e23c40128629063a2b4409e81548167026c48288f90882044c47f8ec10f621eb47668e791bba200434a84ab06ba1e242a18a5d025602cc27e88f282e306040b8890102fe036c47b417f91f2026c48289ff0c3a3c3c47e417191f2026c48285b7153e240c0bf87ad0d22260c47e8e9f009205c20bfc09b02fe24120c0ca9f120505fe755809b16e224120bac09b120a2dc40ba89010136241454f890311f209c439280cb11ea16542db8acf0c3a30e447e4175973205d4334890282eb026c48288f90b4a05d447a8a4f1cc2295c1858ec10ce623fc2df80e10a22081c71782691d4a14341f983f1216e118c2e08e3e82eb171420c83a7229622b42f1834921fa150c72783ab11f905c647a91af11ed056e12d825d1d69026e478809b0c6e3b7418588f9153e0c8c3bc890311e6127c070409b82b6038447c8e8311e60c3c143834311ee041421b8147029a17bc3638181030e062404d832502a1056e47f85cf068623dc18c81c10c621a0c47c815b064623ca0adc4370e5905665ca8fc881a70b6c13c833b01ce224424380c504620ca47c88289025e0bec50c857a818b03142438e41065a09e456b80c9239a083a062c1590b8609e419d8ad722de034c06281c482b318c416f8f4c81a3034435041558b62140a0a9c6550f1d04b6058847281a70b6c06940bd87f602f208ec16309a103f632d80fc822712ac82f40ef89e6094a073c33300aa0cd2042cae90109034e13c819a817f10a423c40bd817a08fa059c65b0ac902a62538c3480db12ec25e803e80ab015419880e680ab2a7c06980b3065e084c05480bf00020154036833104ca37c443691a1063e35fc077829b1901034e05480bf00aa01b4198832f01a6099414a800103d60584077c0c71afe33146ab811703b20b3c38086af0ba60e5464040d38152000402a80b48153000403680c7065e0e54069826502c2053405440d386620cbc0778e58816b241c4788301122902ce197853e80ab0154097806d14a101de4f1815480ab0cc4197807700aa084c059815504ca21b2059d0e9016901561328a9f00ee0cc41978d7f0002034c03b80b3065e044c08e8d5700aa07048028e8712450476810886d1a8a007c0ca8f8f2082331436d8520822702cc0698077065e0a1c089811d037640844368d45003e06547c78cc5025a1acc36c9040823b0a6c08e8d5700aa07648748d050fb61ad438382d4825b0a6c12c87db0ba606fc181870f04f22ab44f5411380ee0cc4197811281a701dc198832f01a62a7c000819d022707ac017805481a701dc198832f1afd01de0638331065e034c13280770002044c8748f8f0032037c05082f71aa633d461a82e304720032089c32f0662034c13280770225039e31880e7041d044e62d8cb680ef21b470582131dba0c6c03b40ef984e1834073c4110c8d034e13280b301a60a6c00040d385720aec198832f01a63e4410987dd10da0c644be8ffb21d232c2069c30f06320032059c0b3017f01b4063885681670cbc6408c5706622e4a048c07b02b1015602a8cc480db0cbc03680912342063c07d80c704ca00640508493170502461988eef017e09d415f84b50b5e01b4132818f018e0cbc0a9846502c6053461886850166024205fc275057e12d40c780c7065e02fc0a986d31cb102fe1988eee816b0bdc1488f8e816700043da80a88157053460c40a99a0a057464040919b6203844428319120d01b6198806d012203dc132832f0152058c63d8fcd1b620ce40b040a9815201b4198849508b902a60c78093896a0162048c2af0c321cbc27a846080db063c063833102a6016425a864c80ab0af46ab40538212043422480df0b0d00a60148b99093900a66878029148900f61f680be805302ec029832d0f8604bc461879f00520e5402a8093007a02a41f984f109a60fdc048846b01560ab432681f500da41143b581d0815702ec09780fb003202840a0813f064228e2054c05301761f0c097832d065e0e5427d848901521932052c141027e2922049c0bb025e0e5427c84ef01261e7c014832f096a0afc05280a983ea0892052c273164a0f2c04e405580aa0cbc3068619055217c2049c0bb025e0e5412680a10036006407d91b50c1a0a247248328812336640af8bf480ab2b040af8b6a80a71f0c3cf8ada807b2fe40af8da080532ee40af8cb8800300045b78029186e02ac05280a91b3e2fbc6b38da9036e3692014cb6f093a00045f780b11b3e0fac6d4400180a6368c0488d9f070a00f465e809318fa00e4000846708d6366c02a8d7d0c9a00a405a8b1680ab015402980911eae13746d4800108ce0cb4416402980a60b2c0ec81e30c9a35546b38265039500060298da30122367c1c2803d197a024c63e811300021adc39884a4800300f465e8039012631f408980d100a6368c02a80911b3e0e140148f57000230dc07884a50e8a1ae4464817f059a400a048c001007a014c6d18cbd0166366c235809318fa034c29e80c9022600e401480911b2e0d8c3938745094900a60148fec81a7014c6d1837d1b3602ce1f18da8800300046d44091872605d2000c0531b4600041c280b28003015402983f71b360fac6cf8f5701220204424814d1cea00046e740918176014c6d1803d197a11ac0498c7d022600a401c8b6f1a02039c5f780ef02b601ac1cb812d1b56) (q (ReplayFast.packedGroup 6 0x14fc03c409988fe0262113c5c70b4a081c8bb8555044d07ee0699188838727c40b38a37063a07ec0e18821145d070e0e18a330b8a0b6613c90ba838707ec0e189c10c3e059c4de8a368387101c0b38a371246457c8218b130019059e0628a33145a05d40fd89c10c3e412c1a181d113e21edc0b3417580963f6a063c45702ea030406381c317322bba0e1c4b708ae18c45ec41799a2233540bc8c4a82eb070c0ba91cc822b2c6408a42d780f20212168c4b7161a117a167c133089d0b36115828703fd0b0e83991c48583193c7ef400f953e003a15dca9f0f6902d654f80b485732a7c21d4051953e0142159ca9f0b090ab654f8f8685572a7c5e342a9953e27ba14fca9f1791047654f811c853b2a7c4624297953e31ba14aca9f1f4d0a4e54f873c84e72a7c3f04271953e2a6a130ca9f1481097e54f894e84b32a7c48a4257953e250a12aca9f12c9094e54f896884a32a7c3f1424d953e292a121ca9f12d908fe54f8a6684732a7c5434233953e26c2118ca9f155108ae54f8a6284532a7c54a4221953e29da107ca9f13a107ee54f8a34815f02bc78941db958a076c0fd90c1024d07ee59882d1093a10e40ed8fcd052a2b143cf8531030e349c6818c7f10761acc3538d1883b72cc4168849d03f609940ed41fb85a2202c59882d1158a085405080190526065c08740938972024a0f6cc6b179507ae54f81eb087600a6014880283d72a7c21d879f183101ae4c1806a83cb171c8bb83bd1355015e2e3805704da17b203dc07b0055078623790b102750776706886283af0ca407341d387d2021a0e5c3490a5a28c20e4c14705d907160a08ea720f506e62658417230101de03b809c836743a481882c8833f198c33285f90bf6158c23882ea82ef382400641558b32257a06dc229180e0aac60d4005800a19ba035ca0f01b601ac50f40db81b61d4c4f940db80ca286c50780db143e24440a0876516020b0c4c040db80c6281c03281551435018e54f8a1d00d6287c48880630f2a27ca031c0651436018c54f8a1d00d6244413c84dd08ce000418289bb13ca136c03f406b80ca031450d4063942e01940318a1a80cb019450f804b00ca287c0358325064626044f98a9f1fb628743519153137501ae0328f9b143d01964888a9f143a0194507406380c62a7c50e406381b6281c1eb89fd141e10dc7398e7d0f4a121c4888ed107f226ea026c06b00c618ac01f83cf009904d616c82d7007d045e06085d0810b021418f8187065a015409a821102ee0c3408b408580aa064419682db16ee021424e850501c22f8c0f68bac810b076c1128ae704ae0384810808517c5066e640829f1a89061e5e682b282ef0844128415d849e2f8c07040d581aa27220a8c0570be502660bb8150812311042c34079826a0cb403c80910131056602a807e81330b7403c832d00aa05341098bc280f3066c06082b505ba2a7c04c84e908fa07ec0ac849d00f242dc1d3818708762bb20acc32d00aa05640ae90f72225057602a832d02ba093c54f8df1033e00020aec19b0182026416e81fd00aa12642a6907682b3066c060809908fa057471f819902b1057654f832d1be201540ae8001049e067e3da83e111d90576196819b0182026423e84e905ba07f415a8fef2226154c0b185810372006c5764099953e066c0cf82dd056a015404c80c1056a0cb46f880011792057452f8b2482bb2f24595815d0ffd0266060822d071a026400c80fb1831067e0cd84870569066e0d98a9f065a01540cd8001044a067c81088ed038a02ec5f141b3838a02ec0d98a9f065a01540008df111da0894573902122261ed411941c585ba06cc54f832d00aa00fc0e281c900022b9c6f891130f6a2e120e4cf5f06ae2a920e2c055044906ce02a832d033f081c115857703b506760e48e030a39045e02a832d042607240e6821104aa02ec1b5803e80ff00ac105804500fe03048598ea9022e084c29f80e70c820d5400a41178056082c022807f1d520cb4428849520e501fe17c82fb065a309a022c4b723a600ae022802b20b6045c112404580fe00ac88a804480ff12dc03f411786764454320407f833a082c82d822500fe0bd4196820b20b6089408b819d844a19340fa905b00562b4a096c07f1905045e8aa819d022e01fc10582fb1ece0b2424b8bd8822f082c5aa8a9f00761342015c9e505b60a2432d802b052e1922015d1291f6e2124876812f0f3e08940cf82db03660a54105915516aa2b9c82d863300563a6c2ad838f0c9900ae26e8eef03220afc25b802b071642d41cd8377022e360c6c28d81196a2f946c4846b0259045e0e2874d199a356c6218d71022e097a0e2c1e303b2352a0dbd1a10675067e7db9020833b2b9c19186891cb1066e5af8f5f01b20bda0c3c5890afe12241fe41819f2205fe14d809a82eb13bc6e34171890e13fc218842f0029003e25b800e82ab18e44b9412b83aa2492059ce050f363a740c1409f8e26026e0aa80e1030204ac479809b120a23e40b880b311ee10dc0ba86271f061e6c32e898309a2027c47e41558136241447c80b311ee10dc0ba86271f061e6c2df85911cd60e843d888f51d9a133c481898311fa384c1cf88ff0a863b14478412b8136241409588f8816723e404d8905016623cc095c753030102ce0b88175153e13441b689030cb602cc04d890511f2) (ReplayFast.packedGroup 6 0x2f0406183cd04ea03cc5bf8055020503ce26d84b1107d02263a581bd00aa022426d879f020502260a680550e96214404480011796035c32d879f020604740a583c703a502260008bcb01ae053432d82f10f3e040c044811d08b60f6c228840081a70cac02a80d318b21e7c07940d38656034c5f380551a3e04ac61a816f01fa33d2095c247213903f6195805501e6034c5bf8be681a70cac5b080551a3e034c0798d8f0f4e208c6c683eb186a05bc67a83df07d203f417988430a0219ec1a640fd80aa0cac4118d8f1a3e36345b083eb186a05bc67a83e901e6135c2f3867b108503ce65b8d1f235a05b43a58cf481a70cac02a8d1f015a03cc069818c81e71f5c3cf8b4a81a71b3477f9097011e33d4038874b1869031e09980588177318463340b78ada3e8432340aba1f60cda051c0bb1f1e027e00c80a0808b08fc52a879d1395008e0bd8cd4802f031c1538055008a04dc00b80111f2228640c98e9b1f3e028c05d80c1013e0c845e180e10022196c7b7802300360a3c81c853708ee04ec814889d054a073c1bf801d175e2af4241409f802e0a9c09b819301763e7c02a8011105a084c0ce824f013d005e06982a7015622ac7b781370326030405d8f9f1432031c02a8045105a136c0a6867d0d36031400b8e090936029404e80b705621aac14a847708962fb205bc0f3053e068c1578375051a438422680b7148d03ce64b82bd19cd034e05582a70406136a055c2a7026e064c06080bb1432031c05580d30c66172c07e840315aa0e9c8e2881e81a704dc50c819301760ffc74d80c715920d1444391c4815705341538137032603040638538813f2e240704045813e13d402a8191065a0ce416b8085026a12b406380450155027e09580d3026e294407980c7065a0b6c16e80b500da02ec04d815d063e408404f412b865a3e6a079c64306e1034e09b91c3065a141205bd1c5088502d616d8078813f066c000404589de011204ac2411c7a40e419440219f22026a008c1650022027c010846709b60f42008c021013e119c0088917200a041404f80210732053464e401186d2119c25b800f05920fac00888ba8043008402782590e92097a032c5b116aa08f404a81528043189c04f804f0042019404d80b5050a187c0c3916c80cb008405b80d3122637b4032861d0bed02de010890901e6244c2db91af121900860278771013602dc0798021025624cc175894d0c0e257a095c04f0ee2026c16d83110c4e16dc72f87b10f5e1eb4392869102ae04ac4c18948825710dc8d7812b125d02de02787710136034c18886271bda055405b40d3885a034c070820703c902de05b836112bd055602786270622397c3d6869113060552046c5b1047a02340124155809e1dc404d8ded0ea625220a9c02501ee12fa079c0d301e6404c0ee80e08257141c30e81528203039c042833681e718cc031409f88ce013c04f80f31c120754070809b062646dc12c40f3809e3824070809f01e61654187846703aa3b2404d40f39c12013c0708201061e0a1c079409f809e027c1298259050e0c3c11780e1040203ce12f82970c0a1e4a04fc09f1c12038204fc04f013e0c4c4a6849f013902de2ca8154813f18c4031c42d009e09e403180f30b8e04040b2809f016d0406080809f01350406062824304b20c440e4825e81e7031412182590c5209e402780e11ffa1ec42d28ecd1c8a09542458ec480c70314027806301c203cc069878b0135018e03181650202027e04f8fce8203171c13c842d016f44142ab85590a9616948bb8511044e099c1ee8237002a12c48c383eb08f5027e1fc91cf22ed018e0628063016e25842cc8917085a013c08080e1013e0b6c17785c708ce09e47a68046813f1664027809b209a1db404f410181a6145404d40b7818a245c13c804f184a15448ae80e10c8e0bbc4b382cb055a2112031c0c5009e02dc08087ad1bba1a444c18063184a154407080f305de364c04d41018c4e0c5c33b40b784f21dc404d80d305b63f3c0708ba70b8e3d3426f91cf223d027e1138e472209024625b817080eb18cc2738646809f013c08584b7009e042c048816500ea398c3e587c909fe06240c78055010a241c0868105196e1ccc00e8817024a078c05b85d6812301d4027810b1cc612bc31a84d3040a02143244075809e042c73189290a8e108420b89251232032c48e404f809e24a403a80c5124901d603a89210a8e24744c1879b0a0e024402789290c9e027c26c8165002e10dc7ed809b20c6241a04fc04f020224a203ac91d0122151c82787a50d261e6c74e87a30e4a1cdc02789290b2a173c32c84dd0c9e027c0b391c50986102c0bb83b5076e10d4300843d0b7201d40e5409f874e37a41cf83591c26088c2a1892308123c92048c04f1252151c30f861d0136248414083af012204aa027c04f0a8e027c48c85c5041a24743cd8e6107423a74760877d12463b2c0b2420d8a8e027c48c804f156a0b64490404f924a151c02789230c4a247404f8e770385013e02789210b6e384c319854912323efc20581650c4e2acc106409f8a8e0bd4492804f124216a41ac8c4d12463e2c312809e809f151c30e804f159d0bd648e854720b2248430e898313fe1e6c0b28dcd1d823b2c49142ed86b2149c22c845c85d7457c203904301c22c4c4b142e5863204140c28ebe85c7))) (q (q (ReplayFast.packedGroup 6 0xc843c682fd08d2356465f405b942200e454b831d00a229f4082862f00b62a4474487af0df20b141638283038227747db89a080b700d454684b70c660dac73782df00b613fc16e8488807300d47318a8c806b0064034803513ba3ed44a6403580a229f4034803509ba00e426d8a11020a049c66a403980323e7401c8a4880d3014453e8a110f421e6c37c8dcd1bee1b147618a970cb218c41e18f9d1f363824524800313423a8c1438be90ee6007443d867f05ca06ec4529007152101461a1801900a227744a6830514222a5c7618e5300690146028805f888218d42874059836a2a3a028ca49006e00fe00c80398606253201bc0350f3637dc4a68a4900322034508403580323cdc7ea8a8f001229c2016c189064e04f40a091290135001e003833a8037196c0a44009801237a41cf81f506b216a41aa802d0036018400a402d807e07bc04b914680370d640fc40099bda006c6f4839f03ea0d642d483b1006a124c0d781f700da00fc09780f50012451c10d83a910a200b414f8011014a336467d841519f100b60d785a90cb612a412483f50f7d00266f4839f03ea07dc03682ed006a00fc07a83cf035e384c6f6849306b200b40a6865b041612a400483e51c1a0d1c03b800300f500b66f4839f03ea07dc03682ed079200d401f80f5025e04441e781af1bda124c1d3801b06b200dc2ae829f00220294016403787ca0fb48708346805b1a2c67b8cd9192e33c4585802d070600e42c7826319d500d66f68359073e37a42d480690736451c10d80fb1532036417d829f0001008653a8f9d1245006e6f6801b0cb611041cf83590c6a1cac285857504dd006e6f6844106b237a431a84ab0e563dcc24983bf03c23f840a681f707ee0d6c56540198036008411890c10031008600d81ff063a017c6d7401b84a60c2c11480190282006c11583230462146c73e85710442017c13d401b84a608a40ff8019099a0d0c118401983fe006c1188f9d0031006e1148253003608cc18e823904a605043a4822b0cb6041419090e704a606240c58271096e014410c8cc080370c7411488410471006611c8f9b0456027418782cd0452051c3028325037e08ca005c257020a0962003c00301cd00167c883288007001403781bd00061d2c223801901062fec087865b05f6087c09c82490c75000e00280550016006c07680550002034c044800504ca06f419580030f3e0ca40c08c66800700040698265000603a414d8089037a0cac01083288007001400380030f3e322a003c0d3000a01bc44b81d90f3e31b2001c00b02de029c069812100aa0224002801b04ca001c62f8c9301ba024c4218d591166119c642837d006a063400186d0806b0bcc26a8c8f07be14041f4867b07a9006e59b816f113e2c6a005c0d300de09948108c2f03b208745d4805506de30ac09080890002001c605829b203e1c0416a40078f3e001603781f10112034c000832b00aa099413b821d043e006c07c800b02e600d405e800506de06941ec902103ce009c01c8bfd16f202a406880bb000e30fc01b8c4507120b4a01bc13312f1001e0138bf317561a94003403595ba1d2c5ba40058036002c0b9805504ee099407c806f043e08740698bfd0112000419580bd06de27240d2902116f202a40ec80d1017600dc0438c45187e0764013803906fa11ac08d8af10009002e02a827704ca03e400d806f043e08740698bfd03e20224000832b166e01f45e980bd004e0dbc4e48c2b00e2023c352871d0d621af42e98c67006a34f401b8d3300b2041c00580871a5a0df4439836503b214a40f48d16810f0fd406b821f07a5016659b8f7507ea08ea01bc39d018d00d601c81e7112631e469882cf1a65006e02a8ca700de08745de80ad004e2c0c10b821f04f209dc13280d317fa022400081bd01f202f401b8c1300e2023c35286a91dfe1c64366818d09ba006c0cc8cb103b22bc41bb805906520b8401a8c570266022c1f4809480370004069808900aa01bc10f8b0304ee099407c80bd139208745de8ca7015a304c038808f0d4a1ac4050801b010e00941d6858e8143033c06b8b4118ad021e02a80d317fa329c044806f043a2ef4056821f160609dc13280f9017a304c038808f1dfe1b340c686a90e321a9401b8027000206f40508af106ee016419482e1006a315c09983e90115006e02a80d317fa329c044806f043a2ef4056821f160609dc13280f9017a304c038808f1dfe1b340c684dd0d4a272401b8027037a0cac00d808701422bc41bb805904de136a050c1e703b2335c1228cb0812b0ddc58183e3086633241dd8379198d01f644b807c80df022406980010656015406182e10d8201bc04a80a102420334079817f18d103ce3cf817319510336000829903be0c1c3818714814300046168299060e1c5436b80f3201206548bd8c2e812b000468a8299060e1c5436b80f3201206548bd8d1680df030c105832b0d82196c170827704ca02240698001037a01543a580a102560bec04a801900de033407e8299013503f668a80ad17ad033607e8d1519ca18340b68ca91a8e38e406640fd85320c1c38a87170dae1a9c804808f17b503ce14c81df0355030e1328093837a0ca2044c0550112289402e812b0f3e2722044c0890002015404982b903d9024e02a808901260b22044c74b037a0cac02a808918a6) (ReplayFast.packedGroup 6 0x8c5ce879f003e009c24e8538804f0114688401f9b62007c19c802b0046344401380530089009e01d804e804734440118db1000205e4015832d1b1e00ac02a801d00e2049441a8d1103c601dc013807302be02bc1c2837d07ce370203bcb9d093a3002038c02b003e0a9c6e2405381460844038403b862e0e62015cb9d003e0b2401580ed14a500ae57e801f01da00ea00fc02b00ee007c3cf8810805700ac03b8053003e1e7c6e3801102164714220846107821c6a029c077173a03b2015c3b900ee45c46f5401f80ee3e7c02a8e9b025207f40158077173a04a40a28f9f1d36006402981fd00aa1e7c0868109003e037c83a81cd00fa093c5c480e102c22db203ec32d005d01ee8e28b9880ef2bf403b811902f101de03b801915fa2ecc400801680f301ec01840779002196c7508077000601e43df849d005501e6750807700060cb40bc865b093a04643c2407783b6036c10a806180c2043463a4071a1d2467c7c7406f96be06da02bd14d09262e2a018c057056a00c202bc0191d36015c06481350061015e05b8ae70129012e03f8006807b016401e805b00ed00660a68018808b36c40be8c4a8063030c0eb40198002026c00c8059006201e406180e700da0ca4058808700ca081c2aa40318032030c00c8059016e027c194800700de01c416f80568033026c00c804b0062114c7d4829c8063026c00c807d00960ab4059830b1f8e1eb473c85710062031c14e818b160e0112063c09b0032012c06381148167026c00c804b00fa0454059829d018f0ae459c40b383161bc45838cdb0062148c15d40458a460ca200cc045053a026c03e80190096015403c86f1006216c405982ad174a17f413084410956297406680c70e560b0c63b40cd8c6a1fec58a85f08167026c03c8484808b011404d804b1a2101f603e856f232101f618282ff0499012e09f814105660c144e1404581360ae460c8493005100c60e1830305fe083a00cc045053a00641a1809b0282030c2ca90010f363a7401884c5147617e407f40458136062c00c814d0282030c318804b19c601e432440198136050400c827d22321d9473e8ec30f4a3ed44db4019813605041548019008a02cc80040458b2a0aa40a0887114aa21d44e58ad90de2062c30f87a30f4a070c02286f5038a1dbc36184a1081a103c5218169088203a40758c4714b61cac7f6834903520a8a00cc0191396026c154814110aa01f40e1401981360aa40668019061e26fa066c09b0552050430f8e051cae0b9c0c1409b8136018a063c1f70729026e04d804f0022031c066830103422b64386879b01c23a746fb81831dbe2542066c04f029a0a5c68840c7809e026c00880010602097c26c85fd0559018e008863500c500562db8595001e102420e8423226200543d88e251ddd00de2ea8036801307ec004406380c6002202bc057001102460488008818b054400440c3818a002205fc24b0011011e0238008817b09ac00440bb87f2002205bc279001102c68bb8008815b17542b540a985560022053c60b001102964e3800881431774004409fa2b6002204ec26d001100360068008812b447400440938baa125a047c487001100860108008811b4614004408b90660022044c8910011021e4d58008810709fc004407da18e002203dc511001101de88f800880e33cfc004406f883e0022036c42d001101a62a8800880cb171c004405b8b8a002202cc5a5001101462ac8008809b155c004403f84d2002201cc10d021e018404f4035865a005c3244019828e0062010c27908d9006670282e90ac6381a006c5a3046900260068009004201443cd8e9d006a25ac0188a89003205042b881b914f1006601a802100120034028879b1d3a00644b581410f4a1b0c34987a10dde1e8c3b788d3119e2a740c58ee10ae20e8c26384c502d205ac27183850162104c01c83a50bf2180c21f811f0e7227d4358868d085603c40d382a0801b3e7401080350032016c0a0806d00b200fc0348065009a1e6c30e8e9d038a131451f84351d2a0032036c03500b60084004805114ca1e6c74e8df70e9e050a034c03f00ca1e6c74e8021006a006470485131ce628fc21a800d89b2044c00640658042199400c4059806a051c01080590031016e0108035003224940a380598166067a01fc0190b32167401f81668043016400c802106060b841a1801080b30064010830300b10086010805b1f3a2492006c09d001a196449181c1237a119c0828631078602dc658405b80420166004896a8043008400c8305001201647ce89ec80b3082c32d80350282002400c8f01051244a40da853f1cea2a8400181ad130629e43cd808d00ca38445aa8e9d088a03dc096849d0062004c83980bf1511008601a800914ca0a7c04e80210f363a7401891bc804300245328035028200644c18a59009a410c0bb85710a861d5c76684071d8a0082004c059013a00d400c8ec30f5a39843488933130600244af4059813a18a418e80351e820062028c0191e6e3f5401c404d94b200240e1403f8012296201cca7900122a8201bc397009a3ee201ac037006a00fc5244037806e00d600c805b006a187c30e805913b900d61658a1100722a5c18e8051006a2a3425b8a7d020a18bc00c864f1cde3bbc61386330a862a442848e890f621eb47668ec50f121e444d082b70422)) (q (ReplayFast.packedGroup 5 0x640a681750039005e00c865b229a127400b401d803e2ce42988c6309b500560028019016a0abc30c860d029a007c017828b051a20b402087fb09561cac7f091c505860d3c1fb8014802f015c5bf8b8a802b438425f401181aa0022002c005003e00447ce84db00be002c0088005002a04dc0c980c118a100567ce801109b618d4005832d0c9100460058005065a0a9c6138dea800b00140ac81630322063c005832d054e1934273808f05e200440218fcf006e2f3a008c03b0011001674d8f9f222a002c196800306423e74008800500fe2f0c21384050c9100460058e9b065a4684044805f002e3fc4056864c8017002c00480b501cd002e29f8df10016002472c829101ce2d7c28b400b861637c4185800b003602ac18580111ece039a008c87f0017002c004830b05c5002e18580e68013002c0318009002201a40288ad30115004600580b7011a008403680a080170074005810b006604c40088f9d002a136c12c890d029e007a00ec03300223e740058945122e005626d801f1ab23a8a005c03300223e7432d804701c200e41858003003a09741059115001625144a88917020a00543aa8e7f126e15745aa84cb043243dc34e909d175d005648b8105086e18bc3f587e70486038437c8ed90eee269c23a835d002a259c0e08ec505821c1416340158b9618cc7ec400b8066004402380390006007400080e104ba096c18585b905c21eec33987af0f661be476c86c9002a094413982570612097c12c800b134e10dc38a871708ea0df4439815b058e048c0c24015808e03842dc80330f7619cc3d686910056005474f806a802b00cc0088f9d0072011c07085b90006007401584170aba172c87b869d00961eec33987af0526012449f8e9f002a10dc01685cd12b9012e486894b009321840e08f5c8057011c07085b9006600443dd8f9d0ce61ecc364820b009224e448684b7002a06240158dd1184e04f417d4049808e03842dc803300221eec7ce86730f5e032c0e88909002a10dc016818f005606441608075126100e601980111f3a00e402a8100807300cc00880471f3a196c18f80991a5236c401c8b331d7a0fac87d80e301ca13fc23b88cc808f00cc00d8010808b0b6c00340338066419c00c40338cb618d4022844100663d2425581970a1e47140d882df20e60a3c7498208808b12bc02484d3012606cc00f401389e20114009800313ca01ba022c4f1002613c41f5879f147900ee887803b000600640b182251786019c0f981f515324534153864c8077058c42882d0805702d40424027808e013404e4023829a007e0158055003e0cb4025801f004600ac03e8018803f) (ReplayFast.packedGroup 4 0x4800300020014001c14d0005000600080590006002c179889f001a001c05b803d014a3d9c16f800f014e2e2a007c003000243e406280972389003600080b701220cea001c0010006023c00940038006004c0008011225200c2001c0030026000402c800f00ca00fc052800d022d000e00a800300f5005632d8013000200c2001c65b0032184c009800f0006000401f8b55056a0aba009c00300b9003e007858d0b06000405e80bb0031003e001858d0b06000405e800e8023001400c400f80320e1c2c18001001e02fc15f400f8b16163400080788007000c00782b9003d003e0018001001e01b424e80a8801f1e7c4e48003000204bc11683951d36001400c80c30106115c7f4806100b6009c19440038f3e00a2000c0030002003c00880050299004600181eb00260044011801f1cea443c06b80250102001408140138f3e00460118003000a007c00d81b3020603e405c8c528003000c00084f1000a008a000c00301de000416480131671000600184ed003e03bc0f680008007005400180450031000e00a80070cb6005400182db09262d7c0084015816a121400280b5029a007c7a484da8007000c00280b5002a0064157860d1e9200d2001c0211f3a007400582f1000643b432d819709b6005c5c781c7161a12cc23b82c28043))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24089 : (runProg 6 (evenMask 217) (s24089,get4 s24089 0) p24089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h64 h78 h79 h86 h91 h94 h96 h103 h106 h109 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24089 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4221 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1038 53),(R Z5452 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2026 103),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z212 65),Z4489,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1235,(R Z5795 u109 109),Z1235,Z1235⟩,⟨Z2222,(R (R Z7144 u64 64) u128 128),Z2222,Z2222⟩,(R Z3258 u128 128)⟩,⟨⟨(R u15 Z500 15),(R Z4795 u78 78),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1507,(R (R Z6230 u64 64) u128 128),Z1507,Z1507⟩,⟨(R Z2505 u128 128),(R (R (R Z7361 u64 64) u94 94) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3582⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z5216 u91 91),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u4 Z1831 4),Z6654,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),(R Z7709 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4282 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1118 86),(R Z5499 u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u103 Z2064 103),Z6934,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z328 u79 79),Z4617,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1310,Z5859,Z1310,Z1310⟩,⟨Z2242,Z7197,Z2242,Z2242⟩,Z3359⟩,⟨⟨(R u4 Z563 4),(R Z4820 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1581 96),Z6302,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2602,(R Z7444 u94 94),Z2602,Z2602⟩,Z3635⟩,⟨⟨(R u65 Z851 65),(R Z5288 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1879 53),Z6716,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2781 117),(R (R Z7759 u46 46) u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4349 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1160,Z5557,Z1160,Z1160⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z7026 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u68 Z371 68),Z4689,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1358,(R Z6016 u46 46),Z1358,Z1358⟩,⟨(R u124 Z2287 124),(R Z7261 u46 46),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3430⟩,⟨⟨(R u15 Z603 15),(R Z4872 u78 78),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u65 Z1692 65),Z6394,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,(R (R Z7521 u64 64) u128 128),Z2665,Z2665⟩,Z3722⟩,⟨⟨Z935,Z5328,Z935,Z935⟩,⟨Z1961,(R Z6769 u94 94),Z1961,Z1961⟩,⟨(R u117 Z2833 117),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4397,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1207 u32 32),Z5580,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z7072 u94 94),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4775 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z6110,Z1447,Z1447⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7304 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3538⟩,⟨⟨Z663,(R Z4893 u78 78),Z663,Z663⟩,⟨Z1779,(R (R Z6532 u64 64) u128 128),Z1779,Z1779⟩,⟨(R u53 Z2724 53),Z7641,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3759⟩,⟨⟨(R u4 Z986 4),(R Z5396 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2007 103),(R Z6829 u94 94),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2891,(R Z4041 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4238,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5477 u91 91),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2030,Z6892,Z2030,Z2030⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z219 65),Z4498,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1268 121),Z5813,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,(R (R Z7162 u64 64) u128 128),Z2226,Z2226⟩,Z3263⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4801 u78 78) u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R Z1524 u22 22) u32 32),(R Z6254 u94 94),(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7387 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3589⟩,⟨⟨Z758,Z5223,Z758,Z758⟩,⟨(R u4 Z1838 4),(R (R Z6670 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2749 117),(R Z7724 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4298,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1125 86),(R Z5508 u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2070,(R Z6943 u47 47),Z2070,Z2070⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z340 4),(R Z4629 u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1322,Z5871,Z1322,Z1322⟩,⟨(R u106 Z2269 106),(R (R Z7214 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3378⟩,⟨⟨(R u68 Z577 68),(R Z4825 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1605 u79 79) u91 91),Z6322,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2613,(R (R Z7460 u64 64) u128 128),Z2613,Z2613⟩,Z3644⟩,⟨⟨Z879,Z5302,Z879,Z879⟩,⟨(R u117 Z1903 117),(R (R Z6730 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4356 u91 91),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1165,(R Z5562 u109 109),Z1165,Z1165⟩,⟨(R u121 Z2125 121),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u124 (R Z3101 u122 122) 124) u128 128)⟩,⟨⟨(R u68 Z378 68),Z4705,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1367,Z6030,Z1367,Z1367⟩,⟨(R Z2320 u46 46),(R (R Z7277 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3465⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4877 u78 78) u109 109),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1712,Z6422,Z1712,Z1712⟩,⟨(R u124 Z2694 124),Z7567,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3727⟩,⟨⟨(R Z964 u91 91),Z5336,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1965,(R Z6783 u94 94),Z1965,Z1965⟩,⟨(R u117 Z2843 117),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z3993 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4408,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1212 86),(R Z5672 u109 109),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2191,(R (R Z7094 u64 64) u128 128),Z2191,Z2191⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z440,(R Z4779 u78 78),Z440,Z440⟩,⟨Z1471,Z6150,Z1471,Z1471⟩,⟨Z2482,Z7323,Z2482,Z2482⟩,Z3548⟩,⟨⟨(R Z675 u46 46),(R Z4899 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u103 Z1796 103),(R (R Z6554 u46 46) u94 94),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2729 53),(R (R Z7659 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3775⟩,⟨⟨(R u68 Z999 68),Z5411,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2011 103),(R Z6839 u94 94),(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2904,(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4249,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),(R (R Z5484 u91 91) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2052 u39 39),(R Z6914 u47 47),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u121 Z2940 121)⟩,⟨⟨Z250,Z4510,Z250,Z250⟩,⟨(R u121 Z1280 121),(R Z5828 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,(R Z7170 u47 47),Z2234,Z2234⟩,Z3331⟩,⟨⟨Z546,(R (R Z4807 u78 78) u91 91),Z546,Z546⟩,⟨Z1566,Z6274,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3595⟩,⟨⟨(R u96 Z804 96),Z5231,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1854 68),(R (R Z6686 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,(R (R Z7732 u64 64) u128 128),Z2753,Z2753⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4309,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,Z5527,Z1129,Z1129⟩,⟨Z2076,Z6976,Z2076,Z2076⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u4 Z347 4),(R Z4642 u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1338 u122 122),Z5970,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u124 Z2276 124),(R (R Z7226 u64 64) u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3415⟩,⟨⟨(R u68 Z586 68),(R Z4844 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1649 96),(R Z6340 u47 47),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2639,(R (R Z7478 u64 64) u128 128),Z2639,Z2639⟩,Z3651⟩,⟨⟨Z899,Z5308,Z899,Z899⟩,⟨Z1924,Z6739,Z1924,Z1924⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4365 u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1177,Z5568,Z1177,Z1177⟩,⟨(R u106 Z2167 106),(R Z7043 u94 94),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u1 Z389 1),Z4718,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1418 u60 60),Z6044,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z7287 u46 46) u47 47),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3472⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4882 u78 78) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u106 Z1746 106),(R (R Z6446 u64 64) u128 128),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u124 Z2703 124),Z7586,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3733⟩,⟨⟨(R Z969 u91 91),Z5361,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1971,(R Z6790 u47 47),Z1971,Z1971⟩,(R u117 Z2847 117),(R Z4013 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4417,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1217 96),(R Z5683 u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2212 u47 47),(R Z7115 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3211⟩,⟨⟨(R Z464 u42 42),(R (R Z4784 u78 78) u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1485,Z6172,Z1485,Z1485⟩,⟨Z2489,(R Z7343 u94 94),Z2489,Z2489⟩,Z3568⟩,⟨⟨(R u15 Z708 15),Z5194,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1805,Z6578,Z1805,Z1805⟩,⟨(R u53 Z2736 53),(R Z7679 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3783⟩,⟨⟨(R u68 Z1008 68),(R Z5419 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2016 103),(R Z6853 u47 47),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2909 u128 128),(R Z4194 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4265,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1105 86),(R Z5490 u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u103 Z2059 103),(R Z6928 u46 46),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z276 u78 78),Z4605,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1299,(R Z5837 u109 109),Z1299,Z1299⟩,⟨Z2238,(R Z7184 u46 46),Z2238,Z2238⟩,Z3352⟩,⟨⟨(R u4 Z555 4),(R Z4814 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u15 Z1570 15),(R Z6284 u47 47),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2582,Z7428,Z2582,Z2582⟩,Z3603⟩,⟨⟨(R u65 Z840 65),Z5281,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1862 68),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R (R Z7750 u46 46) u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4321 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1146,(R Z5551 u109 109),Z1146,Z1146⟩,⟨(R u57 Z2097 57),(R Z7006 u47 47),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z361 68),Z4673,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1346,(R Z5990 u94 94),Z1346,Z1346⟩,⟨(R u106 Z2281 106),(R (R Z7253 u46 46) u94 94),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3422⟩,⟨⟨(R u68 Z592 68),(R (R Z4868 u78 78) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6350,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2660,(R Z7486 u47 47),Z2660,Z2660⟩,Z3691⟩,⟨⟨Z914,(R (R Z5319 u91 91) u109 109),Z914,Z914⟩,⟨(R Z1949 u46 46),(R Z6760 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2810 53),(R (R Z7822 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3966⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4388,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1182,Z5573,Z1182,Z1182⟩,⟨(R u106 Z2177 106),Z7057,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z421 65),(R Z4768 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1432 96),(R Z6092 u47 47),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u103 Z2444 103),(R Z7297 u94 94),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3493⟩,⟨⟨Z655,(R Z4887 u78 78),Z655,Z655⟩,⟨(R u106 Z1755 106),(R (R Z6490 u64 64) u128 128),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u124 Z2710 124),(R (R Z7622 u64 64) u128 128),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3739⟩,⟨⟨(R u4 Z978 4),Z5389,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1975,Z6809,Z1975,Z1975⟩,(R Z2880 u64 64),(R Z4024 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4477,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5704,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2217,(R Z7128 u94 94),Z2217,Z2217⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u106 Z482 106),(R (R Z4791 u78 78) u109 109),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1497 u94 94),(R Z6194 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2498,(R Z7356 u94 94),Z2498,Z2498⟩,Z3575⟩,⟨⟨(R u15 Z716 15),Z5203,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1822 4),(R (R Z6626 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3789⟩,⟨⟨(R u68 Z1015 68),(R Z5445 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2022 103),(R Z6874 u46 46),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u57 Z2917 57),Z4205⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4222 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1039 53),(R Z5453 u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2027 103),Z6884,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z213 65),Z4490,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1239 57),Z5802,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,(R (R Z7151 u64 64) u128 128),Z2223,Z2223⟩,(R Z3259 u128 128)⟩,⟨⟨(R u15 Z506 15),(R Z4797 u78 78),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1510,(R (R Z6232 u64 64) u128 128),Z1510,Z1510⟩,⟨(R Z2506 u128 128),(R Z7367 u47 47),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3583⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z5218 u91 91),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u4 Z1833 4),(R Z6658 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),(R Z7715 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4289,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1121 86),(R Z5501 u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u103 Z2065 103),(R Z6936 u94 94),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z2999⟩,⟨⟨Z334,(R Z4622 u109 109),Z334,Z334⟩,⟨Z1312,Z5864,Z1312,Z1312⟩,⟨(R Z2264 u42 42),(R Z7198 u46 46),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3373⟩,⟨⟨(R u4 Z564 4),(R Z4821 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1583 96),(R Z6310 u94 94),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2607 u122 122),(R Z7448 u94 94),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3639⟩,⟨⟨Z859,(R Z5290 u109 109),Z859,Z859⟩,⟨(R u53 Z1888 53),Z6718,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2782 117),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4353 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,Z5558,Z1161,Z1161⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7028 u47 47),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u68 Z372 68),Z4693,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1363,(R Z6018 u47 47),Z1363,Z1363⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7262 u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3456⟩,⟨⟨Z609,(R Z4874 u78 78),Z609,Z609⟩,⟨(R u65 Z1698 65),(R (R Z6398 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,(R (R (R Z7530 u64 64) u94 94) u128 128),Z2666,Z2666⟩,Z3724⟩,⟨⟨Z938,(R Z5332 u109 109),Z938,Z938⟩,⟨Z1962,Z6774,Z1962,Z1962⟩,⟨(R u117 Z2834 117),(R (R Z7842 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4398,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5582,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R (R u106 Z2187 106) u122 122),Z7073,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z4776 u78 78) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1450,Z6118,Z1450,Z1450⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7306 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3539⟩,⟨⟨Z664,(R Z4894 u78 78),Z664,Z664⟩,⟨(R Z1787 u39 39),(R Z6542 u94 94),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2725 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3761⟩,⟨⟨(R u4 Z987 4),Z5399,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2008 103),(R Z6835 u46 46),(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2895,(R Z4043 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4245,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5479 u91 91),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2044,(R (R Z6900 u64 64) u128 128),Z2044,Z2044⟩,(R u121 Z2937 121)⟩,⟨⟨Z225,Z4505,Z225,Z225⟩,⟨(R u121 Z1270 121),Z5816,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,(R (R Z7166 u64 64) u128 128),Z2230,Z2230⟩,Z3317⟩,⟨⟨(R Z543 u91 91),(R (R Z4804 u78 78) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1553,(R Z6256 u94 94),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7391 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3591⟩,⟨⟨(R u15 Z762 15),Z5226,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u68 Z1848 68),(R Z6674 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),(R (R Z7726 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4300,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R u86 Z1126 86) u94 94),Z5523,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2071,(R (R Z6945 u64 64) u128 128),Z2071,Z2071⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z341 4),(R Z4633 u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1328,Z5954,Z1328,Z1328⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z7217 u94 94),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3380⟩,⟨⟨(R u68 Z580 68),(R Z4840 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1637 96),Z6326,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2623,(R (R Z7467 u64 64) u128 128),Z2623,Z2623⟩,Z3645⟩,⟨⟨(R Z885 u22 22),Z5303,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u117 Z1907 117),Z6732,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4361 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1169,(R Z5564 u109 109),Z1169,Z1169⟩,⟨(R u106 Z2163 106),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨(R u68 Z379 68),Z4713,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,Z6036,Z1394,Z1394⟩,⟨(R u106 Z2385 106),(R (R Z7282 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3467⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4878 u78 78) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1734 u42 42),Z6426,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u124 Z2697 124),(R Z7575 u47 47),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3729⟩,⟨⟨Z966,Z5339,Z966,Z966⟩,⟨Z1966,Z6784,Z1966,Z1966⟩,(R u117 (R u103 Z2844 103) 117),(R Z3995 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4413,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1213 96),Z5676,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2198,Z7098,Z2198,Z2198⟩,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z452,(R Z4780 u78 78),Z452,Z452⟩,⟨Z1472,(R Z6154 u46 46),Z1472,Z1472⟩,⟨Z2484,(R Z7333 u94 94),Z2484,Z2484⟩,Z3550⟩,⟨⟨(R Z676 u46 46),(R Z4900 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u103 Z1797 103),(R (R Z6556 u46 46) u94 94),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2731 53),(R (R Z7666 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3776⟩,⟨⟨(R u68 Z1002 68),Z5413,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2012 103),(R Z6843 u94 94),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R Z2906 u128 128),(R Z4047 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4250,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1067 117),(R (R Z5486 u91 91) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2053 u39 39),(R (R Z6916 u64 64) u128 128),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z254 u22 22),(R Z4589 u109 109),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R Z1282 u91 91),(R Z5830 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2235,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2235,Z2235⟩,Z3337⟩,⟨⟨(R u4 Z548 4),(R (R Z4809 u78 78) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u15 Z1567 15),(R Z6278 u46 46),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2574,(R (R Z7397 u64 64) u128 128),Z2574,Z2574⟩,Z3596⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5233,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1857 68),(R (R Z6688 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2754 53),(R (R Z7738 u47 47) u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4310,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1134,Z5528,Z1134,Z1134⟩,⟨Z2082,(R (R Z6981 u64 64) u128 128),Z2082,Z2082⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u4 Z351 4),(R Z4645 u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5974,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u124 Z2278 124),(R (R Z7237 u64 64) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3417⟩,⟨⟨(R u68 Z587 68),(R Z4845 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6342,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2646,(R (R Z7482 u64 64) u128 128),Z2646,Z2646⟩,Z3671⟩,⟨⟨(R u86 Z901 86),Z5309,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1937,(R (R Z6747 u64 64) u128 128),Z1937,Z1937⟩,⟨Z2806,(R (R Z7796 u64 64) u128 128),Z2806,Z2806⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4374,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1178,Z5570,Z1178,Z1178⟩,⟨(R u106 Z2169 106),Z7044,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u1 Z392 1),Z4719,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6054,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u103 Z2432 103),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3488⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4883 u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u106 Z1749 106),(R (R Z6448 u64 64) u128 128),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u124 Z2706 124),(R (R Z7587 u64 64) u128 128),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3735⟩,⟨⟨Z970,Z5362,Z970,Z970⟩,⟨Z1972,(R (R Z6792 u64 64) u128 128),Z1972,Z1972⟩,(R u117 (R u103 Z2848 103) 117),(R Z4015 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4418,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1218,(R Z5686 u109 109),Z1218,Z1218⟩,⟨(R Z2214 u47 47),(R (R Z7117 u64 64) u128 128),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z466 u42 42),(R Z4785 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1487,Z6174,Z1487,Z1487⟩,⟨Z2491,(R Z7349 u46 46),Z2491,Z2491⟩,Z3570⟩,⟨⟨(R u15 Z710 15),Z5196,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u103 Z1808 103),(R Z6590 u47 47),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2737 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3784⟩,⟨⟨(R u68 Z1010 68),(R Z5425 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2018 103),(R (R Z6855 u64 64) u128 128),(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R Z2910 u128 128),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4266,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1108 86),(R Z5495 u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u103 Z2060 103),(R Z6929 u47 47),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z281,Z4606,Z281,Z281⟩,⟨Z1300,Z5848,Z1300,Z1300⟩,⟨Z2239,(R Z7185 u47 47),Z2239,Z2239⟩,Z3353⟩,⟨⟨(R u4 Z557 4),(R Z4817 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1571,(R (R Z6292 u64 64) u128 128),Z1571,Z1571⟩,⟨Z2583,(R Z7431 u47 47),Z2583,Z2583⟩,Z3613⟩,⟨⟨(R u65 Z843 65),Z5283,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1863 68),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4334 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1151,Z5552,Z1151,Z1151⟩,⟨(R u57 Z2099 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z365 68),Z4678,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1347,Z6006,Z1347,Z1347⟩,⟨(R u124 (R u106 Z2282 106) 124),(R (R Z7254 u47 47) u94 94),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3424⟩,⟨⟨Z595,(R Z4869 u78 78),Z595,Z595⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z6362 u94 94),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2661,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2661,Z2661⟩,Z3718⟩,⟨⟨Z917,(R Z5321 u91 91),Z917,Z917⟩,⟨Z1951,(R Z6761 u47 47),Z1951,Z1951⟩,⟨(R u53 Z2817 53),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3970⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4390 u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1189,Z5576,Z1189,Z1189⟩,⟨(R u106 Z2180 106),(R Z7058 u94 94),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4769 u78 78) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R (R Z6098 u64 64) u128 128),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨(R (R Z2450 u79 79) u109 109),Z7298,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3495⟩,⟨⟨Z657,(R Z4888 u78 78),Z657,Z657⟩,⟨Z1761,(R (R Z6492 u64 64) u128 128),Z1761,Z1761⟩,⟨Z2715,(R Z7624 u47 47),Z2715,Z2715⟩,Z3741⟩,⟨⟨(R u4 Z980 4),(R Z5391 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1976,(R (R Z6817 u64 64) u128 128),Z1976,Z1976⟩,(R Z2881 u64 64),(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4478,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1224 86),Z5707,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2219,(R (R Z7133 u46 46) u94 94),Z2219,Z2219⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z487 u78 78),(R Z4792 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1498 u94 94),Z6210,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2501 u128 128),(R Z7357 u94 94),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3577⟩,⟨⟨(R u15 Z717 15),Z5206,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1825 4),Z6630,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),(R (R Z7693 u46 46) u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3792⟩,⟨⟨(R u68 Z1016 68),(R (R Z5446 u91 91) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2023 103),(R (R Z6877 u64 64) u128 128),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u57 Z2918 57),Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4229,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1043 53),(R (R Z5473 u91 91) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2028 103),Z6886,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z214 65),Z4493,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1242 57),Z5810,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,(R (R Z7157 u64 64) u128 128),Z2224,Z2224⟩,(R Z3260 u128 128)⟩,⟨⟨(R u15 Z512 15),(R Z4798 u78 78),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1519,Z6234,Z1519,Z1519⟩,⟨Z2507,(R (R Z7369 u64 64) u128 128),Z2507,Z2507⟩,Z3585⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z5220 u91 91),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u4 Z1836 4),(R Z6662 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),(R Z7720 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4290,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z5504 u91 91),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u103 Z2066 103),Z6940,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z335 4),(R Z4625 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1316,Z5865,Z1316,Z1316⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z7199 u47 47),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3375⟩,⟨⟨(R u4 Z566 4),(R Z4822 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1588 96),Z6314,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2608 u122 122),(R (R (R Z7452 u64 64) u94 94) u128 128),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3641⟩,⟨⟨Z864,(R Z5291 u109 109),Z864,Z864⟩,⟨(R u53 Z1891 53),Z6722,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4354 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1162,(R Z5559 u109 109),Z1162,Z1162⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7030 u64 64) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨(R u68 Z373 68),Z4701,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1364,Z6022,Z1364,Z1364⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z7264 u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3460⟩,⟨⟨(R u15 Z613 15),(R Z4875 u78 78),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u65 Z1700 65),Z6402,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,(R (R Z7538 u64 64) u128 128),Z2667,Z2667⟩,Z3725⟩,⟨⟨Z940,Z5333,Z940,Z940⟩,⟨Z1963,(R Z6776 u47 47),Z1963,Z1963⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4400,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5583,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R (R u106 Z2188 106) u122 122),Z7077,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4777 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1469,(R Z6130 u94 94),Z1469,Z1469⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7319 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3540⟩,⟨⟨Z666,(R Z4896 u78 78),Z666,Z666⟩,⟨Z1789,(R Z6546 u94 94),Z1789,Z1789⟩,⟨(R u53 Z2726 53),(R (R Z7649 u47 47) u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3762⟩,⟨⟨(R u4 Z989 4),Z5401,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2009 103),(R Z6836 u47 47),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2897,(R Z4044 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4246,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5480 u91 91),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2047,(R Z6907 u94 94),Z2047,Z2047⟩,(R u121 Z2938 121)⟩,⟨⟨Z228,Z4506,Z228,Z228⟩,⟨(R u121 Z1271 121),(R Z5819 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2232,(R (R Z7167 u46 46) u47 47),Z2232,Z2232⟩,Z3321⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4805 u78 78) u91 91) u109 109),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1564,Z6266,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7392 u46 46) u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3593⟩,⟨⟨(R Z784 u32 32),(R Z5227 u109 109),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1851 68),(R Z6678 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4305,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5524 u109 109),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2072,(R (R Z6958 u64 64) u128 128),Z2072,Z2072⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z345 4),(R Z4634 u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5958,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2273,Z7220,Z2273,Z2273⟩,Z3412⟩,⟨⟨(R u68 Z581 68),(R (R Z4841 u78 78) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1638 96),Z6330,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2634,(R (R Z7473 u64 64) u128 128),Z2634,Z2634⟩,Z3647⟩,⟨⟨(R u86 Z895 86),Z5305,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6737,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2787 117),(R (R Z7786 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4362 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1172,(R Z5565 u109 109),Z1172,Z1172⟩,⟨(R u106 Z2164 106),(R (R Z7036 u64 64) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨Z384,Z4714,Z384,Z384⟩,⟨Z1396,Z6040,Z1396,Z1396⟩,⟨(R u106 Z2386 106),(R Z7284 u47 47),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3470⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4879 u78 78) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1735,Z6430,Z1735,Z1735⟩,⟨(R u124 Z2700 124),Z7576,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3730⟩,⟨⟨(R Z967 u91 91),Z5354,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1968,Z6787,Z1968,Z1968⟩,(R u117 Z2845 117),(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4414,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1215,Z5678,Z1215,Z1215⟩,⟨Z2204,(R (R Z7106 u64 64) u128 128),Z2204,Z2204⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z461,(R Z4782 u78 78),Z461,Z461⟩,⟨Z1473,Z6162,Z1473,Z1473⟩,⟨Z2485,Z7334,Z2485,Z2485⟩,Z3563⟩,⟨⟨(R u15 Z706 15),(R Z4903 u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u103 Z1802 103),(R Z6562 u94 94),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2732 53),(R (R Z7672 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3778⟩,⟨⟨(R u68 Z1004 68),Z5414,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2013 103),(R (R Z6844 u46 46) u94 94),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z2907 u128 128),Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4254 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1069 117),(R (R Z5487 u91 91) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2056,Z6919,Z2056,Z2056⟩,(R u121 Z2942 121)⟩,⟨⟨(R u86 Z264 86),Z4594,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1288,(R Z5833 u109 109),Z1288,Z1288⟩,⟨Z2236,(R (R Z7172 u64 64) u128 128),Z2236,Z2236⟩,Z3341⟩,⟨⟨(R u4 Z551 4),(R (R Z4811 u78 78) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1568,(R Z6280 u46 46),Z1568,Z1568⟩,⟨Z2576,(R (R Z7410 u64 64) u128 128),Z2576,Z2576⟩,Z3601⟩,⟨⟨Z811,Z5234,Z811,Z811⟩,⟨(R u68 Z1859 68),(R (R Z6690 u46 46) u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4314 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1135,Z5530,Z1135,Z1135⟩,⟨Z2083,(R (R Z6991 u64 64) u128 128),Z2083,Z2083⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u4 Z352 4),(R Z4646 u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5978,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u106 Z2279 106),(R Z7245 u47 47),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3418⟩,⟨⟨(R u68 Z589 68),(R Z4847 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z6346 u64 64) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2649,(R (R Z7483 u46 46) u47 47),Z2649,Z2649⟩,Z3674⟩,⟨⟨(R u86 Z903 86),Z5312,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1945 u46 46),Z6749,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2807 53),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4376,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1179,Z5571,Z1179,Z1179⟩,⟨(R u106 Z2173 106),Z7048,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z415 65),Z4729,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6078,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2433,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2433,Z2433⟩,Z3489⟩,⟨⟨Z653,(R Z4884 u78 78),Z653,Z653⟩,⟨Z1750,Z6470,Z1750,Z1750⟩,⟨(R u124 Z2707 124),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3737⟩,⟨⟨(R u4 Z973 4),(R Z5382 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1973,(R Z6796 u94 94),Z1973,Z1973⟩,Z2859,(R (R Z4017 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4419,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5698,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R Z2215 u47 47),(R Z7118 u94 94),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u106 Z470 106),(R Z4787 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1495 u94 94),Z6176,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2493,(R (R Z7352 u64 64) u128 128),Z2493,Z2493⟩,Z3572⟩,⟨⟨(R u15 Z711 15),(R Z5200 u109 109),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1815,(R Z6592 u47 47),Z1815,Z1815⟩,⟨(R u117 Z2738 117),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3786⟩,⟨⟨(R u68 Z1012 68),(R Z5427 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2020 103),(R Z6865 u46 46),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R Z2911 u128 128),Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4278,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1114 86),(R Z5497 u91 91),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 Z2061 103),(R (R Z6931 u64 64) u128 128),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u15 Z289 15),Z4613,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1302,Z5849,Z1302,Z1302⟩,⟨Z2240,(R (R Z7187 u64 64) u128 128),Z2240,Z2240⟩,Z3355⟩,⟨⟨(R u4 Z560 4),(R (R Z4818 u78 78) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1572 15),Z6294,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2585,(R (R Z7433 u64 64) u128 128),Z2585,Z2585⟩,Z3620⟩,⟨⟨(R u65 Z845 65),Z5284,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R (R Z7756 u47 47) u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4337 u91 91) u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1154,Z5554,Z1154,Z1154⟩,⟨(R u57 Z2100 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u68 Z366 68),Z4685,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,Z6010,Z1349,Z1349⟩,⟨(R u124 (R u106 Z2284 106) 124),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3425⟩,⟨⟨Z599,(R Z4870 u78 78),Z599,Z599⟩,⟨(R u1 Z1663 1),Z6378,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,(R (R Z7488 u64 64) u128 128),Z2662,Z2662⟩,Z3719⟩,⟨⟨Z922,(R Z5323 u91 91),Z922,Z922⟩,⟨Z1954,(R (R Z6763 u64 64) u128 128),Z1954,Z1954⟩,⟨(R u53 Z2819 53),(R (R Z7832 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z3981 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4392 u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1192,Z5577,Z1192,Z1192⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z7065 u47 47),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3158⟩,⟨⟨(R u65 Z424 65),(R Z4770 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R (R Z6100 u64 64) u128 128),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2454,Z7302,Z2454,Z2454⟩,Z3498⟩,⟨⟨Z658,(R Z4889 u78 78),Z658,Z658⟩,⟨Z1765,Z6510,Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3756⟩,⟨⟨(R u4 Z982 4),(R Z5393 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2004 103),Z6820,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2882,(R Z4029 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4481 u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1226 96),(R Z5792 u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2220,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2220,Z2220⟩,Z3256⟩,⟨⟨Z493,(R Z4793 u78 78),Z493,Z493⟩,⟨Z1499,Z6214,Z1499,Z1499⟩,⟨Z2502,(R (R Z7358 u46 46) u94 94),Z2502,Z2502⟩,Z3578⟩,⟨⟨(R u15 Z719 15),Z5207,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1827 4),(R (R Z6650 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3806⟩,⟨⟨Z1023,(R Z5448 u91 91),Z1023,Z1023⟩,⟨(R u103 Z2024 103),(R (R Z6878 u46 46) u47 47),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u57 Z2921 57),Z4218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4233,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5475 u91 91),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u103 Z2029 103),Z6888,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z218 65),Z4497,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1248 57),Z5812,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,(R Z7160 u47 47),Z2225,Z2225⟩,(R Z3261 u128 128)⟩,⟨⟨Z517,(R (R Z4799 u78 78) u91 91),Z517,Z517⟩,⟨(R (R Z1521 u22 22) u32 32),Z6236,(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7376 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3586⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z5221 u91 91),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u4 Z1837 4),Z6666,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),(R (R Z7722 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4293,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5505 u91 91),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2067,(R Z6942 u46 46),Z2067,Z2067⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z339 4),(R Z4626 u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1317,Z5868,Z1317,Z1317⟩,⟨(R (R Z2268 u42 42) u60 60),(R (R Z7201 u64 64) u128 128),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,Z3376⟩,⟨⟨(R u68 Z574 68),(R Z4824 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1594,Z6318,Z1594,Z1594⟩,⟨(R Z2611 u122 122),(R Z7458 u47 47),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3642⟩,⟨⟨Z866,Z5294,Z866,Z866⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6725,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2784 117),(R (R Z7766 u47 47) u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4355 u91 91),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1163,(R Z5561 u109 109),Z1163,Z1163⟩,⟨(R u121 Z2123 121),(R (R Z7031 u46 46) u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩,⟨⟨(R u68 Z377 68),Z4704,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1366,(R (R Z6026 u64 64) u128 128),Z1366,Z1366⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z7271 u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3462⟩,⟨⟨(R u15 Z615 15),(R (R Z4876 u78 78) u109 109),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1706,(R Z6410 u94 94),Z1706,Z1706⟩,⟨Z2693,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2693,Z2693⟩,Z3726⟩,⟨⟨Z941,Z5335,Z941,Z941⟩,⟨Z1964,(R (R Z6778 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u117 Z2836 117),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4406,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1211 86),Z5586,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2189,(R (R Z7081 u64 64) u128 128),Z2189,Z2189⟩,(R Z3183 u46 46)⟩,⟨⟨Z436,(R Z4778 u78 78),Z436,Z436⟩,⟨Z1470,Z6146,Z1470,Z1470⟩,⟨Z2481,(R Z7322 u94 94),Z2481,Z2481⟩,Z3547⟩,⟨⟨Z669,(R Z4897 u78 78),Z669,Z669⟩,⟨(R Z1790 u39 39),(R Z6550 u94 94),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2728 53),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3763⟩,⟨⟨(R u4 Z990 4),Z5408,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2010 103),(R (R Z6838 u64 64) u128 128),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2901,(R Z4045 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4248,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),(R (R Z5482 u91 91) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2050,(R Z6913 u46 46),Z2050,Z2050⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z249 u22 22),Z4509,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u121 Z1279 121),(R Z5824 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2233,Z2233⟩,Z3325⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4806 u78 78) u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u15 Z1565 15),Z6270,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3594⟩,⟨⟨(R u96 Z803 96),Z5229,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1853 68),Z6682,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2752 117),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4306,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5526,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2073,(R (R Z6970 u64 64) u128 128),Z2073,Z2073⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z346 4),(R Z4635 u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5966,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u124 Z2274 124),(R Z7224 u47 47),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3413⟩,⟨⟨(R u68 Z583 68),(R Z4843 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1640 96),(R Z6334 u46 46),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2635,(R Z7476 u47 47),Z2635,Z2635⟩,Z3649⟩,⟨⟨(R u86 Z897 86),Z5306,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6738 u94 94),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4364 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1176,Z5567,Z1176,Z1176⟩,⟨(R u106 Z2166 106),Z7038,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z387,Z4717,Z387,Z387⟩,⟨(R Z1415 u32 32),Z6042,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2391 106),(R (R Z7286 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3471⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4881 u78 78) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u106 Z1743 106),Z6442,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u124 Z2701 124),(R (R Z7577 u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3732⟩,⟨⟨(R Z968 u91 91),(R Z5355 u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1970,Z6788,Z1970,Z1970⟩,(R u117 (R u103 Z2846 103) 117),(R Z4002 u78 78)⟩⟩,⟨⟨⟨Z175,Z4416,Z175,Z175⟩,⟨(R u96 Z1216 96),Z5679,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2210 u47 47),Z7109,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R Z462 u42 42),(R Z4783 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1484,Z6170,Z1484,Z1484⟩,⟨Z2487,(R (R Z7342 u64 64) u128 128),Z2487,Z2487⟩,Z3566⟩,⟨⟨(R u15 Z707 15),(R Z5193 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u103 Z1803 103),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2735 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3780⟩,⟨⟨(R u68 Z1006 68),Z5417,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2014 103),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u103 Z2014 103),(R u103 Z2014 103)⟩,Z2908,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4258,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1103 86),(R Z5488 u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u103 Z2058 103),Z6923,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u86 Z270 86),Z4597,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1294,(R Z5834 u109 109),Z1294,Z1294⟩,⟨Z2237,(R Z7178 u94 94),Z2237,Z2237⟩,Z3351⟩,⟨⟨(R u4 Z554 4),(R (R Z4812 u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u15 Z1569 15),(R Z6282 u47 47),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2581,(R (R Z7422 u64 64) u128 128),Z2581,Z2581⟩,Z3602⟩,⟨⟨(R u1 Z814 1),Z5249,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2756 53),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4316 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1137,Z5531,Z1137,Z1137⟩,⟨(R u57 Z2095 57),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z353 4),Z4670,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1343,Z5986,Z1343,Z1343⟩,⟨(R u124 (R u106 Z2280 106) 124),(R (R Z7247 u64 64) u128 128),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,Z3420⟩,⟨⟨(R u68 Z590 68),(R Z4848 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z6348 u64 64) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2659,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2659,Z2659⟩,Z3675⟩,⟨⟨(R u86 Z908 86),(R Z5313 u91 91),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1948 u46 46),(R Z6754 u94 94),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2808 53),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3958⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4386,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1180,Z5572,Z1180,Z1180⟩,⟨(R u106 Z2175 106),(R (R Z7052 u64 64) u128 128),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z418 65),Z4730,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1431 96),(R Z6086 u46 46),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u103 Z2435 103),(R (R Z7292 u64 64) u128 128),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3491⟩,⟨⟨Z654,(R Z4885 u78 78),Z654,Z654⟩,⟨(R u106 Z1752 106),Z6486,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u124 Z2709 124),(R (R Z7604 u64 64) u128 128),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3738⟩,⟨⟨(R u4 Z976 4),Z5386,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1974,(R (R Z6805 u64 64) u128 128),Z1974,Z1974⟩,Z2878,(R Z4023 u78 78)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4420,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5703,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2216,(R (R Z7127 u64 64) u128 128),Z2216,Z2216⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u106 Z476 106),(R Z4790 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1496 u94 94),Z6182,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2495,(R Z7354 u94 94),Z2495,Z2495⟩,Z3574⟩,⟨⟨(R u15 Z713 15),Z5202,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1818,(R (R Z6600 u64 64) u128 128),Z1818,Z1818⟩,⟨(R u117 Z2739 117),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3787⟩,⟨⟨(R u68 Z1013 68),(R Z5430 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2021 103),(R (R Z6868 u64 64) u128 128),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u57 Z2914 57),Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4281 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1115 86),(R Z5498 u91 91),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u103 Z2062 103),Z6933,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u103 Z317 103),Z4614,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1305,Z5853,Z1305,Z1305⟩,⟨Z2241,(R Z7192 u94 94),Z2241,Z2241⟩,Z3357⟩,⟨⟨(R u4 Z561 4),(R Z4819 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1573 15),Z6298,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2598,(R (R Z7443 u64 64) u128 128),Z2598,Z2598⟩,Z3633⟩,⟨⟨(R u65 Z849 65),(R Z5286 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R (R Z6710 u64 64) u128 128),Z1871,Z1871⟩,⟨(R u117 Z2780 117),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4345 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1158,Z5555,Z1158,Z1158⟩,⟨(R u57 Z2102 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u68 Z367 68),Z4686,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1352,(R Z6014 u46 46),Z1352,Z1352⟩,⟨(R u124 Z2285 124),Z7260,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3428⟩,⟨⟨(R u15 Z602 15),(R Z4871 u78 78),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u65 Z1689 65),Z6382,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,(R (R Z7511 u64 64) u128 128),Z2663,Z2663⟩,Z3721⟩,⟨⟨Z924,(R Z5326 u91 91),Z924,Z924⟩,⟨Z1959,Z6768,Z1959,Z1959⟩,⟨(R u53 Z2821 53),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4396,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5579,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R (R u106 Z2185 106) u122 122),(R (R Z7067 u64 64) u128 128),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4772 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z6106,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2472,(R Z7303 u46 46),Z2472,Z2472⟩,Z3505⟩,⟨⟨Z660,(R Z4890 u78 78),Z660,Z660⟩,⟨Z1773,(R (R Z6530 u64 64) u128 128),Z1773,Z1773⟩,⟨(R u53 Z2722 53),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3758⟩,⟨⟨(R u4 Z984 4),(R Z5395 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2005 103),(R (R Z6828 u64 64) u128 128),(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R Z2883 u64 64),(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4482 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1228 96),(R Z5794 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2221,(R Z7142 u47 47),Z2221,Z2221⟩,Z3257⟩,⟨⟨(R u15 Z499 15),(R Z4794 u78 78),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1506,(R Z6218 u46 46),Z1506,Z1506⟩,⟨(R Z2503 u128 128),(R (R Z7359 u47 47) u94 94),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3579⟩,⟨⟨(R u15 Z722 15),(R Z5208 u91 91),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1828 4),(R (R Z6652 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),(R (R Z7704 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3808⟩,⟨⟨(R u53 Z1036 53),(R Z5450 u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2025 103),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u57 Z2922 57),Z4220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24089 ok24089)
