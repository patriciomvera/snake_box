import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s37780 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211569) (lf 6789122476433113088020) (lf 90117)) (node (lf 88255274378863047984037892) (lf 112155421147164) (lf 14899707966) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 8855473095452583051340) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 1044959919931719728) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1384593) (lf 139646432673797) (lf 990879889018322966) (lf 1384593)) (node (lf 12550758539) (lf 981879282807242796) (lf 12550758539) (lf 12550758539)) (node (lf 486432745389113412) (lf 981902374564741206) (lf 486432745389113412) (lf 486432745389113412)) (node (lf 1080992018976014504) (lf 639588117061419020) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10805715085) (lf 1008918475643289676) (lf 990906277566218266) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 963865985822670894) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 981902380672499858) (lf 1022425976460066828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 508967238280806448) (lf 972880883000999948) (lf 508967238280806448) (lf 508967238280806448))) (node (node (lf 12416458905) (lf 1144037459580928096) (lf 7674593222366639472676) (lf 12416458905)) (node (lf 135252279705766) (lf 918836586618650682) (lf 135252279705766) (lf 135252279705766)) (node (lf 50033282596890) (lf 124807187480602) (lf 50033282596890) (lf 50033282596890)) (node (lf 2023655) (lf 8560009904213916385294) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1204359) (lf 3227973) (lf 6789194534027151147028) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 131948912164892) (lf 120960238354494) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 117655797940302) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074083391570215076) (lf 114361826566224) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403045515) (lf 1144008872278605868) (lf 122058408378390) (lf 10403045515)) (node (lf 103915728511141) (lf 1008900882584829996) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 1144031961552978006) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958059) (lf 999880490532110348) (lf 1958059) (lf 1958059))) (node (node (lf 10403111059) (lf 126452763508814) (lf 6789194540624220913696) (lf 10403111059)) (node (lf 1466419) (lf 9371981913024715604014) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 1022424877082640398) (lf 119311441748119) (lf 119311441748119)) (node (lf 16174948529) (lf 122060555780108) (lf 16174948529) (lf 16174948529))) (node (node (lf 119859250946186) (lf 1080990363466727526) (lf 7674728330355460833316) (lf 119859250946186)) (node (lf 34088820293658) (lf 8855401027962940342330) (lf 34088820293658) (lf 34088820293658)) (node (lf 123160135155916) (lf 103364831240224) (lf 123160135155916) (lf 123160135155916)) (node (lf 8523726910) (lf 7305739393590442262542) (lf 8523726910) (lf 8523726910)))) (node (node (node (lf 1351813) (lf 3277145) (lf 122058408362004) (lf 1351813)) (node (lf 7046766631) (lf 1144031961552699420) (lf 990906280519008326) (lf 7046766631)) (node (lf 7047094345) (lf 1144040757645852750) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394278) (lf 16846143550) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017453136398098436) (lf 95666438078510) (lf 6493974574551758274586) (lf 81000834017453136398098436)) (node (lf 1433647) (lf 8264952088618760306734) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 1026943868396666976) (lf 53331750412361) (lf 53331750412361)) (node (lf 892973) (lf 999883789067042828) (lf 892973) (lf 892973))) (node (node (lf 810731505810817156) (lf 8926462036) (lf 103364830937120) (lf 810731505810817156)) (node (lf 31339638579237) (lf 981883680853753908) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061472918) (lf 103364025933844) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023603) (lf 6493929531958414721038) (lf 2023603) (lf 2023603))) (node (node (lf 4228128783) (lf 139647037456504) (lf 103365904678960) (lf 4228128783)) (node (lf 4228341807) (lf 9371981919621785370682) (lf 4228341807) (lf 4228341807)) (node (lf 6510215200) (lf 1022418281489170468) (lf 6510215200) (lf 6510215200)) (node (lf 3293449) (lf 999907978457432078) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204817) (lf 102263641554972) (lf 6493947550754970746902) (lf 204817)) (node (lf 15637881001) (lf 126451891093532) (lf 15637881001) (lf 15637881001)) (node (lf 5302214723) (lf 1026943867054456916) (lf 5302214723) (lf 5302214723)) (node (lf 66527500738601) (lf 124809469624400) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 95667109314694) (lf 918836583665713159) (lf 7969786158045244817434) (lf 95667109314694)) (node (lf 131403519221903) (lf 95663149400110) (lf 131403519221903) (lf 131403519221903)) (node (lf 1008921229187940496) (lf 1144040757646000230) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523735119) (lf 747674508118507532) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797335) (lf 1144031961552699399) (lf 8560172043696106668064) (lf 2214797335)) (node (lf 134702859460773) (lf 9371954894725486215220) (lf 134702859460773) (lf 134702859460773)) (node (lf 103971162662587912732344344) (lf 1022413882503069718) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852564565) (lf 7231817309306648477710) (lf 7852564565) (lf 7852564565))) (node (node (lf 2617548835) (lf 98961684070428) (lf 122060556075056) (lf 2617548835)) (node (lf 4765294659) (lf 1144026463994544204) (lf 4765294659) (lf 4765294659)) (node (lf 15101304993) (lf 1022425978204897318) (lf 15101304993) (lf 15101304993)) (node (lf 3211543) (lf 8559964871516177481748) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548871) (lf 3326257) (lf 7969714097152671875092) (lf 548871)) (node (lf 125906229436579) (lf 1008918473160097820) (lf 120959433932868) (lf 125906229436579)) (node (lf 918844288368394372) (lf 9372026965513663807564) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134706081112293) (lf 1022424879901212728) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1646761) (lf 783720902088310828) (lf 999890386807996438) (lf 1646761)) (node (lf 26941055131661) (lf 8265105209906579554348) (lf 26941055131661) (lf 26941055131661)) (node (lf 486432745389064204) (lf 8855446079352376918102) (lf 486432745389064204) (lf 486432745389064204)) (node (lf 909387) (lf 999877191997177868) (lf 909387) (lf 909387))) (node (node (lf 14027071633) (lf 1035940073541779532) (lf 122060555894810) (lf 14027071633)) (node (lf 132503030849709) (lf 981880384332185646) (lf 132503030849709) (lf 132503030849709)) (node (lf 522465940991524932) (lf 124809469067276) (lf 522465940991524932) (lf 522465940991524932)) (node (lf 16175194321) (lf 936825693676224524) (lf 16175194321) (lf 16175194321))) (node (node (lf 3959660571) (lf 1080989262411497477) (lf 990888686051000356) (lf 3959660571)) (node (lf 135251876954262) (lf 1035930175722340410) (lf 135251876954262) (lf 135251876954262)) (node (lf 121510733439131) (lf 1022431474957811738) (lf 121510733439131) (lf 121510733439131)) (node (lf 545000433883349080) (lf 7674584203072756809742) (lf 545000433883349080) (lf 545000433883349080)))) (node (node (node (lf 1335435) (lf 3162439) (lf 7969786154746709934100) (lf 1335435)) (node (lf 11745435815) (lf 119852807913500) (lf 14899970110) (lf 11745435815)) (node (lf 8486466154191170060422) (lf 1035947767908483150) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 4353927054535982596134) (lf 14765490275) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 13624369291) (lf 95666437734446) (lf 120956345892886) (lf 13624369291)) (node (lf 130304812916909) (lf 1026915281094344748) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854107422429315212) (lf 9371954915616207143002) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056363) (lf 999881590043754508) (lf 2056363) (lf 2056363))) (node (node (lf 14161240211) (lf 131950455947342) (lf 7674638256163890004000) (lf 14161240211)) (node (lf 3959840787) (lf 8264979113515059462196) (lf 3959840787) (lf 3959840787)) (node (lf 135804250415303) (lf 120955809325070) (lf 135804250415303) (lf 135804250415303)) (node (lf 974899) (lf 6051198666989325418510) (lf 974899) (lf 974899))) (node (node (lf 18143888236557) (lf 1144040757645852679) (lf 122060555976740) (lf 18143888236557)) (node (lf 103916399648923) (lf 8855419042361449857082) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202833862875) (lf 1022425977802244128) (lf 140202833862875) (lf 140202833862875)) (node (lf 2089201) (lf 936852086116188174) (lf 2089201) (lf 2089201)))) (node (node (node (lf 188423) (lf 3228009) (lf 122055723302932) (lf 188423)) (node (lf 3825606697) (lf 119854821228572) (lf 122060556255302) (lf 3825606697)) (node (lf 14564270279) (lf 981902372551442516) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243941) (lf 1022435875822960708) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918813498284261508) (lf 98964972617780) (lf 7231844337501482516506) (lf 918813498284261508)) (node (lf 26941189316623) (lf 837765193437495342) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 9371981940512506298464) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177901) (lf 6789122472035066576908) (lf 16175177901) (lf 16175177901))) (node (node (lf 98966248267908) (lf 139646433132551) (lf 122058408460320) (lf 98966248267908)) (node (lf 522448346657734676) (lf 98964100251700) (lf 522448346657734676) (lf 522448346657734676)) (node (lf 48934106603593) (lf 1130511268542185492) (lf 48934106603593) (lf 48934106603593)) (node (lf 1859795) (lf 7231799294908138962958) (lf 1859795) (lf 1859795))) (node (node (lf 4228046863) (lf 981879282806915100) (lf 972880885416919088) (lf 4228046863)) (node (lf 1432213954964701230) (lf 112155823816780) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 123710025212065) (lf 1022424878559035428) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260685) (lf 990910674807488526) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598041) (lf 5637373959) (lf 7674539171474529533974) (lf 598041)) (node (lf 3959791659) (lf 139646433427484) (lf 3959791659) (lf 3959791659)) (node (lf 6107521035) (lf 1144037459110920276) (lf 6107521035) (lf 6107521035)) (node (lf 108807751488355205487591464) (lf 122060287008856) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3288473615) (lf 1080966174076698682) (lf 990893083426488346) (lf 3288473615)) (node (lf 1071953480082866342) (lf 1080959575597367342) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8855446076609772716176) (lf 1022398488668962828) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114734831) (lf 7231916387398939181068) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410069) (lf 1144034160575987717) (lf 8560181050895361425440) (lf 3825410069)) (node (lf 9002857885867424759972) (lf 9371972909123995729972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509769) (lf 1022425977131155478) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443539636) (lf 999883789201260558) (lf 16443539636) (lf 16443539636))) (node (node (lf 11476967587) (lf 1080962874132037660) (lf 120958897029176) (lf 11476967587)) (node (lf 14161584323) (lf 963882478497087564) (lf 14161584323) (lf 14161584323)) (node (lf 15101206689) (lf 1044959919260631078) (lf 15101206689) (lf 15101206689)) (node (lf 3211553) (lf 6789095454835348815892) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548883) (lf 3227961) (lf 6789140490831622602772) (lf 548883)) (node (lf 125906229502117) (lf 112158239719452) (lf 122059750867024) (lf 125906229502117)) (node (lf 1026932878649892996) (lf 123151745450062) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 134705812644005) (lf 124809335210040) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1812045835) (lf 94567060324396) (lf 999895884366217238) (lf 1812045835)) (node (lf 486415151055323172) (lf 963864886311043116) (lf 486415151055323172) (lf 486415151055323172)) (node (lf 121509793849485) (lf 8855464093750886432854) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958125) (lf 6493920523659648335884) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 112159112495180) (lf 846766900636844064) (lf 1543675923)) (node (lf 11879686313) (lf 1008901982096457774) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 1022401787338113038) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 7969876222341210996748) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6107127827) (lf 125353252028516) (lf 990893084097576996) (lf 6107127827)) (node (lf 11511308765289616048152) (lf 981886979388637242) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956933029675210) (lf 124809469181978) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 544999333566283832) (lf 7674593210272011567118) (lf 544999333566283832) (lf 544999333566283832)))) (node (node (node (lf 1597603) (lf 3342663) (lf 846777894947979284) (lf 1597603)) (node (lf 127005338427555) (lf 131948912214044) (lf 999907982081310788) (lf 127005338427555)) (node (lf 4899528773) (lf 1080987063388209230) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 15235530940) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 24740957888523) (lf 1008901980485435397) (lf 990900779739562006) (lf 24740957888523)) (node (lf 130303739076749) (lf 9371981911925203976236) (lf 130303739076749) (lf 130303739076749)) (node (lf 495439944778072134) (lf 8855473103149164445786) (lf 495439944778072134) (lf 495439944778072134)) (node (lf 7584194661) (lf 6493947545257412608012) (lf 7584194661) (lf 7584194661))) (node (node (lf 29139004497941) (lf 139647037456462) (lf 8560081971703559094304) (lf 29139004497941)) (node (lf 12148170915) (lf 8265060178308352278580) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 1044959917650018318) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023669) (lf 666610814337318926) (lf 2023669) (lf 2023669))) (node (node (lf 17594132414476) (lf 131950456012912) (lf 8560081975002093977638) (lf 17594132414476)) (node (lf 1126003273486385306) (lf 8855446063959214129210) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1144037465621479638) (lf 120957017284640) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162371) (lf 972855590743687182) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1237127) (lf 3252619) (lf 990906277163565076) (lf 1237127)) (node (lf 11879653543) (lf 1080987063388209180) (lf 8560262142076933308496) (lf 11879653543)) (node (lf 15638012101) (lf 1080981565829988436) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642343) (lf 1022431477910601798) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1171471) (lf 1008905281503756340) (lf 990879889286758426) (lf 1171471)) (node (lf 4058562945784431853606) (lf 8855274920576303972398) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 101553901350691461298454544) (lf 8855473108646722584676) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1957999) (lf 7969714092754625363980) (lf 1957999) (lf 1957999))) (node (node (lf 10256777027746147745798) (lf 1035945571099918422) (lf 120957016981536) (lf 10256777027746147745798)) (node (lf 103915996995749) (lf 963869284357554228) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426882073) (lf 120956211978260) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007157) (lf 990874390923231246) (lf 2007157) (lf 2007157))) (node (node (lf 2214830105) (lf 810743593928343580) (lf 120958090723376) (lf 2214830105)) (node (lf 12685025441) (lf 1144026463994495052) (lf 12685025441) (lf 12685025441)) (node (lf 15101321425) (lf 1022435873675477028) (lf 15101321425) (lf 15101321425)) (node (lf 3244303) (lf 1044957168870948878) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253511) (lf 125351036682247) (lf 6493974572352735019030) (lf 1253511)) (node (lf 11745468587) (lf 7527082324569524437036) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 1144039658134208596) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 16846143708) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435957261) (lf 1144016568860000314) (lf 120958896783386) (lf 5435957261)) (node (lf 1071952929991475342) (lf 981880382318870574) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5704933443) (lf 1022407284762116108) (lf 5704933443) (lf 5704933443)) (node (lf 17114718383) (lf 999895883695128588) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155865) (lf 1026943869269082208) (lf 8560226086891635212320) (lf 5973155865)) (node (lf 9002857885867424645268) (lf 1080962874669400116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866687640) (lf 124809469149206) (lf 123159866687640) (lf 123159866687640)) (node (lf 8121147479) (lf 846764700405596174) (lf 8121147479) (lf 8121147479))) (node (node (lf 1351717) (lf 102259816349724) (lf 7674728341350577111096) (lf 1351717)) (node (lf 8338874188302428700867) (lf 8486511192379956658252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 138001327194160) (lf 843875) (lf 843875)) (node (lf 3227941) (lf 7674539170375017906196) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3244351) (lf 990882087907393556) (lf 1204357)) (node (lf 8412526040113556504708) (lf 119852807864348) (lf 127558114312296) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 139646433132622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229124) (lf 107764756799556) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9597722763) (lf 1035922479140667399) (lf 999900282412793878) (lf 9597722763)) (node (lf 97318390292621) (lf 8855419034664868462636) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 1035945570093285462) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941675) (lf 7231790286609372577804) (lf 1941675) (lf 1941675))) (node (node (lf 10134659219) (lf 117656804573262) (lf 6789149504627947126816) (lf 10134659219)) (node (lf 132503030833297) (lf 1026916380605972526) (lf 132503030833297) (lf 132503030833297)) (node (lf 531473140380483654) (lf 1022418280012775438) (lf 531473140380483654) (lf 531473140380483654)) (node (lf 132507057660081) (lf 990906276626694156) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120409073868939) (lf 1144039658134208519) (lf 120958896865316) (lf 120409073868939)) (node (lf 1515689) (lf 1080966172667183162) (lf 1515689) (lf 1515689)) (node (lf 9224371956382669815962) (lf 1022408385615937568) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089087) (lf 792711603903922190) (lf 2089087) (lf 2089087)))) (node (node (node (lf 303109) (lf 3260753) (lf 103364025630740) (lf 303109)) (node (lf 1384489) (lf 1026938369496236060) (lf 8560226106682844512324) (lf 1384489)) (node (lf 5436416069) (lf 125352379449422) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 114355853721662) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 42334217805837) (lf 1035923580733145134) (lf 122060555862038) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 6862999539014284247086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 495439394686681102) (lf 9372026973210245202010) (lf 495439394686681102) (lf 495439394686681102)) (node (lf 893029) (lf 7305604284502109274124) (lf 893029) (lf 893029))) (node (node (lf 83418980732527781374738436) (lf 123154362794068) (lf 7969822190140798730272) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 1008905279020580916) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571270) (lf 1022407285298987028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007219) (lf 990873291411587086) (lf 2007219) (lf 2007219))) (node (node (lf 2214813711) (lf 1144046255808168048) (lf 828759092620623920) (lf 2214813711)) (node (lf 12685107373) (lf 8855464078357723643962) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 138003608764448) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 7305793436785970806798) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204807) (lf 98964972404764) (lf 122060555845652) (lf 204807)) (node (lf 12416524453) (lf 1080989262411497500) (lf 122060556402776) (lf 12416524453)) (node (lf 8560262142083443769540) (lf 1035947767908483156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500754985) (lf 1044959921408114758) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370723237347941498886) (lf 98964972961844) (lf 846766900234190874) (lf 81605370723237347941498886)) (node (lf 97318524510375) (lf 918829987132964910) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178579089) (lf 9372026978707803340900) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584210991) (lf 846766899294666764) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429642899) (lf 117655797940229) (lf 7674728328156437577760) (lf 14429642899)) (node (lf 134702859493557) (lf 9371927873127721943092) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526426865737) (lf 1022401787874983958) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121131061) (lf 6125012664882062114830) (lf 8121131061) (lf 8121131061))) (node (node (lf 6509830161) (lf 1080959575597105180) (lf 990906279042613296) (lf 6509830161)) (node (lf 1515697) (lf 1026932871938080844) (lf 1515697) (lf 1515697)) (node (lf 15101305049) (lf 1022413883576811558) (lf 15101305049) (lf 15101305049)) (node (lf 3277077) (lf 7674521155976508391444) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253509) (lf 131948911755271) (lf 7231844335302459260950) (lf 1253509)) (node (lf 11745452195) (lf 94563637772332) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 131949449314388) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461608) (lf 5903597691702104670220) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731956877) (lf 112159112200268) (lf 972862187813453850) (lf 9731956877)) (node (lf 62125695672361) (lf 95665565368366) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 103363489062924) (lf 14430134467) (lf 14430134467)) (node (lf 62129722499121) (lf 990893082486964236) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14563877015) (lf 1080987063388209159) (lf 122060555943968) (lf 14563877015)) (node (lf 16577405079) (lf 918836584202731578) (lf 16577405079) (lf 16577405079)) (node (lf 1794139) (lf 1022407285701640218) (lf 1794139) (lf 1794139)) (node (lf 17114783975) (lf 7674566188674247294990) (lf 17114783975) (lf 17114783975))) (node (node (lf 55528357437477) (lf 1035930175722176540) (lf 107764756545598) (lf 55528357437477)) (node (lf 55530505183301) (lf 8486529206778466173004) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 936845486160740400) (lf 1892579) (lf 1892579)) (node (lf 3211559) (lf 8559982885914686996500) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 846764700808249364) (lf 90119)) (node (lf 88255274414891845003001860) (lf 112155823800348) (lf 127555966140478) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 1035940072535146572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 4280131071041755430980) (lf 103366441852984) (lf 4280131071041755430980) (lf 4280131071041755430980))) (node (node (lf 1646737) (lf 139646903238684) (lf 999887088273063958) (lf 1646737)) (node (lf 6862972516324592599178) (lf 1008900880974118956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 360330306353922060) (lf 9371927891819419615318) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 893003) (lf 7674485122781442850828) (lf 893003) (lf 893003))) (node (node (lf 11879456909) (lf 1026932874152804428) (lf 999913476820959258) (lf 11879456909)) (node (lf 11216124826914795094032) (lf 9371909855430677545006) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972369477) (lf 1022431474018287628) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194345) (lf 120958896668684) (lf 16175194345) (lf 16175194345))) (node (node (lf 14563942553) (lf 1144037459110920199) (lf 6789194542823244169252) (lf 14563942553)) (node (lf 135252279705750) (lf 9371864826031473524794) (lf 135252279705750) (lf 135252279705750)) (node (lf 122610379350227) (lf 84669039624218) (lf 122610379350227) (lf 122610379350227)) (node (lf 2023639) (lf 6493992582353198022670) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1335431) (lf 3260741) (lf 846773496901402644) (lf 1335431)) (node (lf 10847144904496058220550) (lf 8053702684) (lf 122059749982270) (lf 10847144904496058220550)) (node (lf 127008023044291) (lf 1144031961552699470) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 124808529936464) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 1144008871808172039) (lf 1044938477710147606) (lf 11476787339)) (node (lf 97318390243469) (lf 9371954890327439704108) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 8486511200076538052698) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859787) (lf 8559955859918876213260) (lf 1859787) (lf 1859787))) (node (node (lf 12013723795) (lf 126452897726542) (lf 846773497706709024) (lf 12013723795)) (node (lf 3959857203) (lf 1080959576134516782) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881991) (lf 936826794463068174) (lf 122610110881991) (lf 122610110881991)) (node (lf 8892402629997261095088) (lf 1044956069225103372) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 981886983751221386) (lf 126452763656294) (lf 990899681167441956) (lf 981886983751221386)) (node (lf 34088820228122) (lf 963872582892437562) (lf 34088820228122) (lf 34088820228122)) (node (lf 14832845004) (lf 124807187529760) (lf 14832845004) (lf 14832845004)) (node (lf 17114783967) (lf 7674674275065304383502) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1613957) (lf 3293529) (lf 1044938477575929876) (lf 1613957)) (node (lf 3288670245) (lf 1008926169741606940) (lf 999913479773749318) (lf 3288670245)) (node (lf 7047159881) (lf 131949449314382) (lf 7047159881) (lf 7047159881)) (node (lf 9076843046387410583718) (lf 127558583386174) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112711552835723) (lf 1144009971319816197) (lf 6789122479731647971354) (lf 112711552835723)) (node (lf 26941189349415) (lf 8855247898978539700270) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192783) (lf 9371972933313251541088) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315497005) (lf 8559982881516640485388) (lf 7315497005) (lf 7315497005))) (node (node (lf 83572884127876) (lf 8053751815) (lf 936852087324147744) (lf 83572884127876)) (node (lf 31339638579221) (lf 1008905279020630068) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 124807187431444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056419) (lf 6789077437138304417806) (lf 2056419) (lf 2056419))) (node (node (lf 1812127759) (lf 94563234840604) (lf 882808892869345328) (lf 1812127759)) (node (lf 69823216705583) (lf 1080966173204283450) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332220182560) (lf 103365099675684) (lf 53332220182560) (lf 53332220182560)) (node (lf 3326217) (lf 8560181040999756775438) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335889) (lf 112159246352412) (lf 846761402407534614) (lf 335889)) (node (lf 8560118009301034123428) (lf 1144040757645852700) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107553867) (lf 1035951066443415636) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642281) (lf 1044959922079203408) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 102263507501114) (lf 990888685379911706) (lf 1187857)) (node (lf 96218744414351) (lf 981880382318821422) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080978823225868432) (lf 1144046255204139120) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523735087) (lf 990883186882166796) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410071) (lf 1026940570734198874) (lf 7674737335355692335136) (lf 3825410071)) (node (lf 134702859460757) (lf 8486529193584326639668) (lf 134702859460757) (lf 134702859460757)) (node (lf 103972048106303450790821912) (lf 103364160151574) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7852564533) (lf 7674539167076483022862) (lf 7852564533) (lf 7852564533))) (node (node (lf 2885984291) (lf 1008905279020367900) (lf 1044956071641022512) (lf 2885984291)) (node (lf 5033746499) (lf 8265105227498765598796) (lf 5033746499) (lf 5033746499)) (node (lf 15101272273) (lf 1022431475763118118) (lf 15101272273) (lf 15101272273)) (node (lf 3277079) (lf 5903651739295679725588) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155659) (lf 3309875) (lf 990879888884105236) (lf 155659)) (node (lf 99517413531813) (lf 1026932871938015260) (lf 122058945560644) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 1144026463994839116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132933) (lf 1022425979412856888) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7379454317793767374980) (lf 918828890909671468) (lf 846773497035620374) (lf 7379454317793767374980)) (node (lf 24741897609229) (lf 8412679162496524402732) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301387) (lf 1008923972329013334) (lf 121510062301387) (lf 121510062301387)) (node (lf 909355) (lf 5903624713299868942348) (lf 909355) (lf 909355))) (node (node (lf 14027202705) (lf 1080976069681348684) (lf 1044956070164627482) (lf 14027202705)) (node (lf 11879702697) (lf 9371927869829187059758) (lf 11879702697) (lf 11879702697)) (node (lf 522465940991524884) (lf 1044959917515800588) (lf 522465940991524884) (lf 522465940991524884)) (node (lf 16175194289) (lf 120955674804236) (lf 16175194289) (lf 16175194289))) (node (node (lf 6107144219) (lf 1080989263820882020) (lf 999895885305741348) (lf 6107144219)) (node (lf 1515577) (lf 1080966172667134010) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 1022435873004388378) (lf 121510733373595) (lf 121510733373595)) (node (lf 545000433883349048) (lf 999889286759481358) (lf 545000433883349048) (lf 545000433883349048)))) (node (node (node (lf 1597579) (lf 3211591) (lf 990888684977258516) (lf 1597579)) (node (lf 127005338443943) (lf 123151745450012) (lf 127558247841854) (lf 127005338443943)) (node (lf 1035945575462789254) (lf 119854821228622) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 4058752127208773959718) (lf 15235514556) (lf 4058752127208773959718) (lf 4058752127208773959718))) (node (node (lf 7453250302387237781643) (lf 95666571952174) (lf 122055857520662) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 9371972904725949218860) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 8855464095949909688410) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1663147) (lf 8559964867118130970636) (lf 1663147) (lf 1663147))) (node (node (lf 7748434236364146507923) (lf 8926462030) (lf 7969786161343779700768) (lf 7748434236364146507923)) (node (lf 11289668610479358230546) (lf 837768494790950964) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 119311441649815) (lf 124809334865934) (lf 119311441649815) (lf 119311441649815)) (node (lf 811091) (lf 6124985643284297842702) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 131949449314309) (lf 6789194543922755797030) (lf 15944730714125)) (node (lf 103916399583387) (lf 981886981401952314) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202833862871) (lf 1022431475360464928) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089185) (lf 120958896685070) (lf 2089185) (lf 2089185)))) (node (node (node (lf 319495) (lf 3309929) (lf 1044916484390240276) (lf 319495)) (node (lf 7046832169) (lf 1144034160575987740) (lf 1044957172629045318) (lf 7046832169)) (node (lf 15638012103) (lf 1008923970718318676) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755045) (lf 124809335308356) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046280383705464964) (lf 98964972666932) (lf 7305631313796454940698) (lf 7527046280383705464964)) (node (lf 34637904994319) (lf 837765193840148526) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 1080987063925211232) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676941) (lf 846764700271378444) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 139647037456468) (lf 1044938478381236256) (lf 1237015)) (node (lf 522446697188851732) (lf 1144013269855010868) (lf 522446697188851732) (lf 522446697188851732)) (node (lf 66526426882133) (lf 1022425976996937748) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859763) (lf 7305586271203111387150) (lf 1859763) (lf 1859763))) (node (node (lf 17593931055118) (lf 1080958476085461020) (lf 120958896963632) (lf 17593931055118)) (node (lf 12685090993) (lf 963882476215320652) (lf 12685090993) (lf 12685090993)) (node (lf 123710025179345) (lf 1022425978070679588) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326221) (lf 999917874062229518) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598057) (lf 117656804573212) (lf 7969687076654419230742) (lf 598057)) (node (lf 3959808043) (lf 6641611587432091074604) (lf 3959808043) (lf 3959808043)) (node (lf 99739700883462732043010058) (lf 1035953265466703956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751488355205353373736) (lf 124809469689944) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5435957263) (lf 1080966172666970119) (lf 103364428283930) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 95665565319214) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 1022399588180606988) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 7674638245168773726220) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972893717) (lf 1144034161046044762) (lf 7969930276531855818784) (lf 5972893717)) (node (lf 9002857885867424759956) (lf 8855473082258443518004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509721) (lf 1022431474689376278) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023543) (lf 6125039686479826386958) (lf 2023543) (lf 2023543))) (node (node (lf 12013838499) (lf 98964099989532) (lf 122058408656952) (lf 12013838499)) (node (lf 13624729795) (lf 9371909871923351961676) (lf 13624729795) (lf 13624729795)) (node (lf 8302034753247350751392) (lf 1022418282294476848) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244321) (lf 846761402273316884) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548899) (lf 3277113) (lf 846766899831537684) (lf 548899)) (node (lf 6641602578041397330052) (lf 1144026463994478620) (lf 120960776110168) (lf 6641602578041397330052)) (node (lf 1630279) (lf 126450682986574) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 124809469427768) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 2885787659) (lf 94566926155820) (lf 828744798969462806) (lf 2885787659)) (node (lf 486415151055323148) (lf 9371909854331165917228) (lf 486415151055323148) (lf 486415151055323148)) (node (lf 121510062301381) (lf 1026938370838528086) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941731) (lf 6789068428839538032652) (lf 1941731) (lf 1941731))) (node (node (lf 1812111379) (lf 1144026464464650316) (lf 990882088712699936) (lf 1812111379)) (node (lf 132503030833321) (lf 9371954891426951331886) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106587207) (lf 1022405085873045518) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507057856689) (lf 990899679556829196) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6107127819) (lf 125352379449351) (lf 8560118002699601379364) (lf 6107127819)) (node (lf 1405189058262794264) (lf 1008908577555513402) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9224371956933029675162) (lf 138003608715290) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089211) (lf 999890386271125518) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 7969822183543728963604) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 8053751836) (lf 8560181070686570725444) (lf 15503515811)) (node (lf 5436416071) (lf 123153356161102) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777063) (lf 127555966140515) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 42334217674763) (lf 1008901980485435399) (lf 999907978994302998) (lf 42334217674763)) (node (lf 130304812884109) (lf 1080958476622889004) (lf 130304812884109) (lf 130304812884109)) (node (lf 4058644027621966921742) (lf 1035947769116541018) (lf 4058644027621966921742) (lf 4058644027621966921742)) (node (lf 925805) (lf 6789095450437302304780) (lf 925805) (lf 925805))) (node (node (lf 46731190542357) (lf 123151745449989) (lf 846777895753285664) (lf 46731190542357)) (node (lf 12148170899) (lf 8855355988668131672116) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 1022399588717477908) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056437) (lf 7305577264003856629774) (lf 2056437) (lf 2056437))) (node (node (lf 15944663597068) (lf 1144046255204073477) (lf 8560118003799113007142) (lf 15944663597068)) (node (lf 9224218816401005428890) (lf 1008908579166224442) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139653010940122) (lf 124809335013408) (lf 139653010940122) (lf 139653010940122)) (node (lf 3195139) (lf 120955809021966) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1368199) (lf 3187075) (lf 999913476418306068) (lf 1368199)) (node (lf 12416524455) (lf 123153356161052) (lf 122060556337232) (lf 12416524455)) (node (lf 14564335817) (lf 117655797940308) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243913) (lf 1022435875957178438) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3154255887) (lf 1035926879268028468) (lf 999887088541499418) (lf 3154255887)) (node (lf 4058499894839557275662) (lf 837765196256067630) (lf 4058499894839557275662) (lf 4058499894839557275662)) (node (lf 101553901350691461164236816) (lf 1035953266674679908) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211047) (lf 990879888347234316) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268893331) (lf 1080981567239487574) (lf 122056528609312) (lf 10268893331)) (node (lf 103915996995733) (lf 9371909858729212428340) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287332425) (lf 124809334915092) (lf 53332287332425) (lf 53332287332425)) (node (lf 991349) (lf 999881590177972238) (lf 991349) (lf 991349))) (node (node (lf 2214830097) (lf 95662746484764) (lf 122057602351152) (lf 2214830097)) (node (lf 1548465) (lf 963882476215369804) (lf 1548465) (lf 1548465)) (node (lf 123710025113761) (lf 124809335046180) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326223) (lf 5903633724897170210836) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384583) (lf 125353386082332) (lf 6789122477532624715798) (lf 1384583)) (node (lf 11611234467) (lf 8264952087519248678956) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 1080990361923141716) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404841) (lf 127558584336488) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288604689) (lf 1144016568389681159) (lf 122058408411162) (lf 3288604689)) (node (lf 1450033) (lf 1008901980485746734) (lf 1450033) (lf 1450033)) (node (lf 5704933395) (lf 1022408384273760268) (lf 5704933395) (lf 5704933395)) (node (lf 1144046262788341934) (lf 8560081960708442816524) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10268893333) (lf 1026943869403299936) (lf 990910676015448096) (lf 10268893333)) (node (lf 12416606359) (lf 9372026952319524274228) (lf 12416606359) (lf 12416606359)) (node (lf 119311374549144) (lf 138003608682518) (lf 119311374549144) (lf 119311374549144)) (node (lf 8523800679) (lf 720654009865863182) (lf 8523800679) (lf 8523800679))) (node (node (lf 29140078338083) (lf 102260219002908) (lf 999913478834225208) (lf 29140078338083)) (node (lf 1613893) (lf 8855446073854818779212) (lf 1613893) (lf 1613893)) (node (lf 811075) (lf 124806381420592) (lf 811075) (lf 811075)) (node (lf 3260709) (lf 7969687075554907602964) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 6789149498030877360148) (lf 1335429)) (node (lf 8412526040113757855876) (lf 123151745400860) (lf 127558248530024) (lf 8412526040113757855876)) (node (lf 98531217785703672605851654) (lf 1008923970718318670) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229092) (lf 124807724630084) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403029131) (lf 1080958477495304236) (lf 103364159848470) (lf 10403029131)) (node (lf 103915460059301) (lf 9371927868729675431980) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323533) (lf 9371981935014948159574) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958115) (lf 7674512144379207122956) (lf 1958115) (lf 1958115))) (node (node (lf 10403094675) (lf 123154228576334) (lf 990883188224344096) (lf 10403094675)) (node (lf 16174686377) (lf 9371972905825460846638) (lf 16174686377) (lf 16174686377)) (node (lf 531473140380483606) (lf 103363623280654) (lf 531473140380483606) (lf 531473140380483606)) (node (lf 16175145169) (lf 999913475881435148) (lf 16175145169) (lf 16175145169))) (node (node (lf 102264984453258) (lf 1144039658738401380) (lf 122058408493092) (lf 102264984453258)) (node (lf 1515673) (lf 102262635135034) (lf 1515673) (lf 1515673)) (node (lf 123709890977997) (lf 1022413883174158368) (lf 123709890977997) (lf 123709890977997)) (node (lf 8523792494) (lf 7674638246268285353998) (lf 8523792494) (lf 8523792494)))) (node (node (node (lf 565253) (lf 3342673) (lf 936852086518841364) (lf 565253)) (node (lf 2751782949) (lf 1035945568885194780) (lf 990910678431367236) (lf 2751782949)) (node (lf 5973286981) (lf 1144039658134208590) (lf 5973286981) (lf 5973286981)) (node (lf 131407143297191) (lf 124808529051710) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 80999653353768227677749252) (lf 1080959575597105157) (lf 1044957169407819798) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 810743595673223214) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 1144034160576233562) (lf 1712209) (lf 1712209)) (node (lf 7315693645) (lf 7674539165976971395084) (lf 7315693645) (lf 7315693645))) (node (node (lf 83418980840614172431630340) (lf 126452763508820) (lf 990893083829141536) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 1080962874132250676) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 1022408384810631188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056439) (lf 999880490666328078) (lf 2056439) (lf 2056439))) (node (node (lf 4228128795) (lf 139646433427461) (lf 990893084902883376) (lf 4228128795)) (node (lf 103916399665325) (lf 1026922977675739194) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332287299617) (lf 1044959918857977888) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211529) (lf 999906878945787918) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335879) (lf 98959536390151) (lf 1044956069761974292) (lf 335879)) (node (lf 15637749925) (lf 125352379449372) (lf 1044956074325377112) (lf 15637749925)) (node (lf 1663051) (lf 1080983764853276756) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 972891875365814352) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 783705509597364358) (lf 98964099989511) (lf 747682204699901978) (lf 783705509597364358)) (node (lf 97318524510351) (lf 8265060175009817395246) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353737) (lf 1144039658134372452) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735143) (lf 7231862344203410636812) (lf 8523735143) (lf 8523735143))) (node (node (lf 963853893275631750) (lf 117656670634070) (lf 7969876233336327274528) (lf 963853893275631750)) (node (lf 101716973625493) (lf 8486511179185817124916) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865689) (lf 1022405086409916438) (lf 66526426865689) (lf 66526426865689)) (node (lf 958565) (lf 6493947546356924235790) (lf 958565) (lf 958565))) (node (node (lf 53328528777233) (lf 95665565057052) (lf 999913478297354288) (lf 53328528777233)) (node (lf 1515681) (lf 1035940071327039564) (lf 1515681) (lf 1515681)) (node (lf 123709890961569) (lf 103365233893414) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293461) (lf 7969669061156398088212) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384581) (lf 131950455947292) (lf 7305631311597431685142) (lf 1384581)) (node (lf 12550791339) (lf 1026915279751987244) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 1144046255204073556) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855486620552901755048) (lf 6124958620587021942796) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10805715087) (lf 963882479369502796) (lf 120956614328346) (lf 10805715087)) (node (lf 62125695672337) (lf 1144009971320127534) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 124807187365900) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 999900281741705228) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805780629) (lf 123153356161029) (lf 1044956070567280672) (lf 10805780629)) (node (lf 12013854871) (lf 8043699252721969889338) (lf 12013854871) (lf 12013854871)) (node (lf 6107578442) (lf 1022413882771505178) (lf 6107578442) (lf 6107578442)) (node (lf 17114783959) (lf 7969714093854136991758) (lf 17114783959) (lf 17114783959))) (node (node (lf 55528894308389) (lf 1080966172666970140) (lf 114361826410558) (lf 55528894308389)) (node (lf 55531042054213) (lf 8855464088253328293964) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 1022431476434206768) (lf 1859779) (lf 1859779)) (node (lf 3309863) (lf 6051252713483388846100) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155655) (lf 3260721) (lf 720657308400746516) (lf 155655)) (node (lf 88255274414894044227608580) (lf 963882476215304220) (lf 936856487249707076) (lf 88255274414894044227608580)) (node (lf 97926681115943860034904068) (lf 9371981929517390020684) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 4280131071041755430948) (lf 124807187726392) (lf 4280131071041755430948) (lf 4280131071041755430948))) (node (node (lf 1384601) (lf 139646432673799) (lf 8560009908611962896406) (lf 1384601)) (node (lf 1417261) (lf 94566053740588) (lf 1417261) (lf 1417261)) (node (lf 486432745389113356) (lf 8412724221582542372950) (lf 486432745389113356) (lf 486432745389113356)) (node (lf 892971) (lf 7969633027961332547596) (lf 892971) (lf 892971))) (node (node (lf 14026940557) (lf 1026932871938015239) (lf 990910675612794906) (lf 14026940557)) (node (lf 11216124826914660876304) (lf 8265123225404600696878) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972369429) (lf 1022435872064864268) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192074449) (lf 122058408296460) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14564139161) (lf 1144037459715145824) (lf 846773497975144484) (lf 14564139161)) (node (lf 1107986675349635222) (lf 102260219166778) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610379350219) (lf 1022424877887946778) (lf 122610379350219) (lf 122610379350219)) (node (lf 66528440295513) (lf 846766899428884494) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1597575) (lf 3293509) (lf 792714902438805524) (lf 1597575)) (node (lf 10847144907794660253702) (lf 139646433083420) (lf 120960775290942) (lf 10847144907794660253702)) (node (lf 963880284776317062) (lf 1008926169741606990) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 57731273252903) (lf 118759873077336) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624270987) (lf 810743599364210734) (lf 936831191234363414) (lf 13624270987)) (node (lf 130304007577765) (lf 8486529189186280128556) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 8855446081551400173658) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859755) (lf 846759202713157644) (lf 1859755) (lf 1859755))) (node (node (lf 14161207443) (lf 131950321729614) (lf 792721499508572192) (lf 14161207443)) (node (lf 3557187619) (lf 9372026949020989390894) (lf 3557187619) (lf 3557187619)) (node (lf 135804653084887) (lf 1022431474152505358) (lf 135804653084887) (lf 135804653084887)) (node (lf 974947) (lf 5682263785514463297550) (lf 974947) (lf 974947))) (node (node (lf 981886983751221386) (lf 1144040757645852677) (lf 990906278237306916) (lf 981886983751221386)) (node (lf 32438948806682) (lf 9371909862027747311674) (lf 32438948806682) (lf 32438948806682)) (node (lf 15034196172) (lf 124805307678752) (lf 15034196172) (lf 15034196172)) (node (lf 17114718431) (lf 999900281875922958) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1105927) (lf 3318163) (lf 936830091722735636) (lf 1105927)) (node (lf 3825541157) (lf 1035947767908483100) (lf 990910678565584966) (lf 3825541157)) (node (lf 13490512069) (lf 1144046255204073550) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 1022425980218163268) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 1144009971790233646) (lf 846764701210902554) (lf 112711552868493)) (node (lf 26941189349391) (lf 810743598491795502) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412305) (lf 8855473106447699329120) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177957) (lf 6125039685380314759180) (lf 16175177957) (lf 16175177957))) (node (node (lf 810731505810817156) (lf 139646433132549) (lf 972880884343177248) (lf 810731505810817156)) (node (lf 31339638464533) (lf 1026919677798547508) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 124804502372372) (lf 1777753) (lf 1777753)) (node (lf 2056403) (lf 846759202847375374) (lf 2056403) (lf 2056403))) (node (node (lf 4228079639) (lf 94563637493788) (lf 891816092124102704) (lf 4228079639)) (node (lf 8523341883) (lf 9372026955618059157562) (lf 8523341883) (lf 8523341883)) (node (lf 123710025212121) (lf 124807187562532) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195149) (lf 990906276760911886) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598033) (lf 5234720775) (lf 693636810148102166) (lf 598033)) (node (lf 1400875) (lf 131949449314332) (lf 1400875) (lf 1400875)) (node (lf 5302214667) (lf 1080987063388209236) (lf 5302214667) (lf 5302214667)) (node (lf 108807456308923179341512744) (lf 120960775381080) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140973581) (lf 963872580610506759) (lf 846777895350632474) (lf 1140973581)) (node (lf 131403384938639) (lf 1008901980485697582) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080987069898653840) (lf 16845865059) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7449731119) (lf 846773496364531724) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893719) (lf 1080983766262743130) (lf 990900780410650656) (lf 5972893719)) (node (lf 134702322458773) (lf 8855464075059188760628) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048137830297584074776) (lf 124807187447830) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852433461) (lf 7969687072256372719630) (lf 7852433461) (lf 7852433461))) (node (node (lf 3422855203) (lf 1026919677798285340) (lf 103366441549880) (lf 3422855203)) (node (lf 13356277955) (lf 8486466156383682871372) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 1022435873809694758) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293463) (lf 6125012668180596998164) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548875) (lf 3178809) (lf 999887088138846228) (lf 548875)) (node (lf 125905692598437) (lf 1035940071326973980) (lf 120959568150598) (lf 125905692598437)) (node (lf 1026930679425286276) (lf 117653516222542) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132901) (lf 1022431476971077688) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1138699) (lf 918828887084204039) (lf 792716001950433302) (lf 1138699)) (node (lf 26941055082509) (lf 8486466138791496826924) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 9371954913417183887446) (lf 114912724082829) (lf 114912724082829)) (node (lf 614443) (lf 6051198665889813790732) (lf 614443) (lf 614443))) (node (node (lf 7674638256168252850316) (lf 1080976068271767559) (lf 6493992592248802672672) (lf 7674638256168252850316)) (node (lf 11879702673) (lf 8486511175887282241582) (lf 11879702673) (lf 11879702673)) (node (lf 522464291522641940) (lf 1022398488803180558) (lf 522464291522641940) (lf 522464291522641940)) (node (lf 132507191877809) (lf 122055186432012) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738724379) (lf 1080989262411497479) (lf 8560081973902582349860) (lf 50031738724379)) (node (lf 66524279119897) (lf 102262635085882) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610245066907) (lf 124809334964250) (lf 122610245066907) (lf 122610245066907)) (node (lf 545000433883217976) (lf 846767998940528654) (lf 545000433883217976) (lf 545000433883217976)))) (node (node (node (lf 1335443) (lf 3227975) (lf 999895884231999508) (lf 1335443)) (node (lf 15503532199) (lf 125351037141020) (lf 7674737355146901635140) (lf 15503532199)) (node (lf 1035945575395639430) (lf 1144034160575987790) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 4353900032388126785574) (lf 16846127292) (lf 4353900032388126785574) (lf 4353900032388126785574))) (node (node (lf 1155085) (lf 95666437783598) (lf 1044917583901868054) (lf 1155085)) (node (lf 103915460010125) (lf 8855473077860397006892) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139655) (lf 1026940569861783642) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224444023323630321834) (lf 5903651734897633214476) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1220629) (lf 139646903238734) (lf 990888685782564896) (lf 1220629)) (node (lf 1482931) (lf 9371783757939645825076) (lf 1482931) (lf 1482931)) (node (lf 135804250415255) (lf 138003474399246) (lf 135804250415255) (lf 135804250415255)) (node (lf 679987) (lf 6493920524759159963662) (lf 679987) (lf 679987))) (node (node (lf 18143888187405) (lf 131950321795184) (lf 846773498109362214) (lf 18143888187405)) (node (lf 1126003273486450858) (lf 9371927876426256826426) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140202699612375) (lf 972865487086747680) (lf 140202699612375) (lf 140202699612375)) (node (lf 1974497) (lf 122058408312846) (lf 1974497) (lf 1974497)))) (node (node (node (lf 581639) (lf 3342697) (lf 7674728321559367811092) (lf 581639)) (node (lf 7046897705) (lf 1026943867054456860) (lf 990910679236673616) (lf 7046897705)) (node (lf 14027399365) (lf 1026938369496236116) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498697) (lf 124809469526084) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918828891447050372) (lf 963869285229969460) (lf 7674566195271317061658) (lf 918828891447050372)) (node (lf 34637770743823) (lf 8264979110216524578862) (lf 34637770743823) (lf 34637770743823)) (node (lf 101553310987325458780586000) (lf 9372026976508780085344) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676909) (lf 720652910354235404) (lf 15906676909) (lf 15906676909))) (node (node (lf 5838675991) (lf 1008923970718318599) (lf 936836688792502304) (lf 5838675991)) (node (lf 522448346657619988) (lf 8265105214304626065460) (lf 522448346657619988) (lf 522448346657619988)) (node (lf 66526963769431) (lf 1022431474555158548) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 7674521152677973508110) (lf 1728691) (lf 1728691))) (node (node (lf 34087008157710) (lf 94566053412892) (lf 122058408591408) (lf 34087008157710)) (node (lf 12685090977) (lf 1008918473160114252) (lf 12685090977) (lf 12685090977)) (node (lf 15101321433) (lf 936838889090973732) (lf 15101321433) (lf 15101321433)) (node (lf 3162383) (lf 122060555796494) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760605869320014184452) (lf 123151744991237) (lf 990876590483390486) (lf 79791760605869320014184452)) (node (lf 3959775267) (lf 783720901215895596) (lf 3959775267) (lf 3959775267)) (node (lf 13758980291) (lf 1080989262411497556) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404901) (lf 1044959922616074328) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 2214731789) (lf 102263507845178) (lf 936852086921494554) (lf 2214731789)) (node (lf 1071953480082866318) (lf 1144009971320078382) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 5839167571) (lf 1022401787203895308) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 7969786150348663422988) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825475609) (lf 1144034160575987719) (lf 990906277968871456) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 1035926878395613236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866687688) (lf 1022435872735952918) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523817079) (lf 6493974567954688507918) (lf 8523817079) (lf 8523817079))) (node (node (lf 11476983971) (lf 1144013269854748700) (lf 972878680487870520) (lf 11476983971)) (node (lf 14161600707) (lf 8855419052257054507084) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 103365904982064) (lf 1859683) (lf 1859683)) (node (lf 3178789) (lf 693635710636474388) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309881) (lf 738671706910261268) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 5637783580) (lf 122060287737944) (lf 8412490009117514285188)) (node (lf 56630151028807) (lf 131948912214094) (lf 56630151028807) (lf 56630151028807)) (node (lf 130307497435301) (lf 1044959920468590648) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5033271307) (lf 1026915279751708679) (lf 7674674279463350894614) (lf 5033271307)) (node (lf 486413501586505740) (lf 8265123224305089069100) (lf 486413501586505740) (lf 486413501586505740)) (node (lf 130306155323589) (lf 9371972927815693402198) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056429) (lf 846758103201513484) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 8926167118) (lf 999889287967440928) (lf 1812127763)) (node (lf 11879686289) (lf 8486529190285791756334) (lf 11879686289) (lf 11879686289)) (node (lf 48934106587159) (lf 1022407284896333838) (lf 48934106587159) (lf 48934106587159)) (node (lf 16175177937) (lf 8560172032700990390284) (lf 16175177937) (lf 16175177937))) (node (node (lf 6107389979) (lf 1144039658134208517) (lf 103365099372580) (lf 6107389979)) (node (lf 11511308765289616048152) (lf 1026922976333430842) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956933029609626) (lf 1044959918455324698) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056411) (lf 6789194530728616263694) (lf 2056411) (lf 2056411)))) (node (node (node (lf 106501) (lf 3211601) (lf 990893083023835156) (lf 106501)) (node (lf 15503581351) (lf 139646433132572) (lf 7969930296323065118788) (lf 15503581351)) (node (lf 5973286983) (lf 1144037459110920270) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288199) (lf 127558584074344) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 24740957921293) (lf 1026916381478387758) (lf 990906277297782806) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 9372026947921477763116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 495439944778072078) (lf 9371981937213971415130) (lf 495439944778072078) (lf 495439944778072078)) (node (lf 7584194637) (lf 846761401736445964) (lf 7584194637) (lf 7584194637))) (node (node (lf 46732801187861) (lf 123154228576340) (lf 828750296527601696) (lf 46732801187861)) (node (lf 1532083) (lf 918833288083767348) (lf 1532083) (lf 1532083)) (node (lf 135804653068439) (lf 1022401787740766228) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007267) (lf 7674512145478718750734) (lf 2007267) (lf 2007267))) (node (node (lf 17594132365324) (lf 1144046255673950320) (lf 122056931262502) (lf 17594132365324)) (node (lf 1126002723126591642) (lf 9371954898024021098554) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139653010940118) (lf 138003474546720) (lf 139653010940118) (lf 139653010940118)) (node (lf 3227907) (lf 122055320649742) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1630343) (lf 3219847) (lf 990910675210141716) (lf 1630343)) (node (lf 15637749927) (lf 1144037459110920220) (lf 1044956073788506192) (lf 15637749927)) (node (lf 15638077641) (lf 1144031961552699476) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243881) (lf 124809335324742) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5301739535) (lf 1080962875541815348) (lf 8560009910810986151962) (lf 5301739535)) (node (lf 4058562945784431853582) (lf 9371783754641110941742) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 132505178579145) (lf 9371981942711529554020) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523751535) (lf 999887087601975308) (lf 8523751535) (lf 8523751535))) (node (node (lf 118207768879251) (lf 1080981565829988359) (lf 1044923081460006944) (lf 118207768879251)) (node (lf 103916265447589) (lf 8265123228703135580212) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769429) (lf 124809469132820) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121131109) (lf 8559964868217642598414) (lf 8121131109) (lf 8121131109))) (node (node (lf 6509830173) (lf 95663149137948) (lf 7674728336952530599984) (lf 6509830173)) (node (lf 1548449) (lf 981896874993287244) (lf 1548449) (lf 1548449)) (node (lf 15101321377) (lf 124809469263908) (lf 15101321377) (lf 15101321377)) (node (lf 3178773) (lf 6789077440436839301140) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646727) (lf 126452897726492) (lf 846764700942467094) (lf 1646727)) (node (lf 12550774955) (lf 810742498980167724) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 126451891093588) (lf 14698504331) (lf 14698504331)) (node (lf 132506789388489) (lf 127558584352872) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5436088337) (lf 112159112151116) (lf 1044938477978583066) (lf 5436088337)) (node (lf 62125695688749) (lf 1026916379263664174) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107619411) (lf 1022413881831981068) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 846777894411108364) (lf 1974385) (lf 1974385))) (node (node (lf 10805780631) (lf 1080987063388209157) (lf 999917875270189088) (lf 10805780631)) (node (lf 12416508055) (lf 1144013269855305780) (lf 12416508055) (lf 12416508055)) (node (lf 1008925627905540248) (lf 1044959918186889238) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523800663) (lf 7231844330904412749838) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528357404707) (lf 981886979388424220) (lf 999917876880801848) (lf 55528357404707)) (node (lf 55531042021443) (lf 1008918474770874444) (lf 55531042021443) (lf 55531042021443)) (node (lf 811043) (lf 1022424879364341808) (lf 811043) (lf 811043)) (node (lf 3309861) (lf 990876590349172756) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 747678906165018644) (lf 1597573)) (node (lf 1368103) (lf 125351037091868) (lf 120959567183934) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 1026938369496236110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8707908163813707907236) (lf 108864268427334) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476770955) (lf 1080958476085460999) (lf 972880883672088598) (lf 11476770955)) (node (lf 95119232770189) (lf 8412724198492798189612) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 1080981566367072342) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056431) (lf 7969660049559096819724) (lf 2056431) (lf 2056431))) (node (node (lf 12013707411) (lf 123154362794062) (lf 999890387479085088) (lf 12013707411)) (node (lf 16174686353) (lf 8855473078959908634670) (lf 16174686353) (lf 16174686353)) (node (lf 531472590289027094) (lf 124807187382286) (lf 531472590289027094) (lf 531472590289027094)) (node (lf 16175145137) (lf 990910674673270796) (lf 16175145137) (lf 16175145137))) (node (node (lf 119857170497674) (lf 1080990363332509798) (lf 936838887815757860) (lf 119857170497674)) (node (lf 1531963) (lf 1144016568389894202) (lf 1531963) (lf 1531963)) (node (lf 123160135155916) (lf 1130500274231050272) (lf 123160135155916) (lf 123160135155916)) (node (lf 69826908110910) (lf 999895883829346318) (lf 69826908110910) (lf 69826908110910)))) (node (node (node (lf 1155205) (lf 3178841) (lf 972880883537870868) (lf 1155205)) (node (lf 3288670247) (lf 1080981565829988380) (lf 8560262135479863541828) (lf 3288670247)) (node (lf 7047028805) (lf 1080990361923141710) (lf 7047028805) (lf 7047028805)) (node (lf 135805189808295) (lf 118753900298302) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000833945388945089052676) (lf 1080959577006932014) (lf 6051252716781923729434) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 810743596075876398) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 8486529217773582450784) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315693613) (lf 7969687071156861091852) (lf 7315693613) (lf 7315693613))) (node (node (lf 83418980840616371656237060) (lf 131950321729620) (lf 999900283083882528) (lf 83418980840616371656237060)) (node (lf 12550824083) (lf 98964100202548) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 1022413882368851988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023651) (lf 5682272792713718054926) (lf 2023651) (lf 2023651))) (node (node (lf 2214780943) (lf 139646903238776) (lf 999900284157624368) (lf 2214780943)) (node (lf 12685058221) (lf 9371972912422530613306) (lf 12685058221) (lf 12685058221)) (node (lf 6510280784) (lf 1022408385884373028) (lf 6510280784) (lf 6510280784)) (node (lf 3227913) (lf 7969885230639977381902) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598023) (lf 98965106622492) (lf 1044957169273602068) (lf 598023)) (node (lf 12416589993) (lf 1144039658134208540) (lf 127558248792168) (lf 12416589993)) (node (lf 5302231115) (lf 119854821228628) (lf 5302231115) (lf 5302231115)) (node (lf 62129454227497) (lf 1022435876628267088) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 79174434898054) (lf 98965107179572) (lf 846773497304055834) (lf 79174434898054)) (node (lf 97318524477583) (lf 918829989548884014) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353681) (lf 1080990362460094566) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927759) (lf 990882087370522636) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253401) (lf 117656804851798) (lf 990899680899006496) (lf 1253401)) (node (lf 134702591025317) (lf 8855446060660679245876) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769417) (lf 1022407285433204758) (lf 66526963769417) (lf 66526963769417)) (node (lf 958549) (lf 846761401870663694) (lf 958549) (lf 958549))) (node (node (lf 10625756950164750401552) (lf 1144009971319816220) (lf 990910677089189936) (lf 10625756950164750401552)) (node (lf 1450145) (lf 1080976068271833164) (lf 1450145) (lf 1450145)) (node (lf 15101305041) (lf 124805710331942) (lf 15101305041) (lf 15101305041)) (node (lf 3326229) (lf 990874391325884436) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646725) (lf 8053293063) (lf 7674566193072293806102) (lf 1646725)) (node (lf 11745452171) (lf 94566053691436) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 139646433427540) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 6493893502061884063756) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879456911) (lf 963882479503720524) (lf 122056125956122) (lf 11879456911)) (node (lf 11215841098488869093392) (lf 8265105211006091182126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 124803965501452) (lf 14698569923) (lf 14698569923)) (node (lf 508967238281003088) (lf 103363488759820) (lf 508967238281003088) (lf 508967238281003088))) (node (node (lf 12416393365) (lf 123154228772960) (lf 1044957170078908448) (lf 12416393365)) (node (lf 16577257623) (lf 8265060181606887161914) (lf 16577257623) (lf 16577257623)) (node (lf 6107578394) (lf 1022418280818081818) (lf 6107578394) (lf 6107578394)) (node (lf 2089207) (lf 990879888481452046) (lf 2089207) (lf 2089207))) (node (node (lf 55528894341157) (lf 102262634922012) (lf 118759872987198) (lf 55528894341157)) (node (lf 55531042086981) (lf 1026932873280389196) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 1022435874480783408) (lf 1859747) (lf 1859747)) (node (lf 3326247) (lf 6125039689778361270292) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286727) (lf 3309873) (lf 7674566191972782178324) (lf 286727)) (node (lf 99517413499043) (lf 981896874993221660) (lf 972885284268736580) (lf 99517413499043)) (node (lf 125907840311491) (lf 1080976068808933452) (lf 125907840311491) (lf 125907840311491)) (node (lf 4280131069392286416932) (lf 124806918291512) (lf 4280131069392286416932) (lf 4280131069392286416932))) (node (node (lf 1646745) (lf 139647037456412) (lf 999889287296352278) (lf 1646745)) (node (lf 26941055131685) (lf 1144008871808499756) (lf 26941055131685) (lf 26941055131685)) (node (lf 486431095920295948) (lf 8486511197877514797142) (lf 486431095920295948) (lf 486431095920295948)) (node (lf 909411) (lf 990869992742436876) (lf 909411) (lf 909411))) (node (node (lf 11879587985) (lf 1035940073407561804) (lf 999917874867535898) (lf 11879587985)) (node (lf 11879702701) (lf 8855419035764380090414) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 124809334849548) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074417) (lf 1044938477039058956) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269787) (lf 1035953267547095140) (lf 792723698531827748) (lf 1269787)) (node (lf 135252279607446) (lf 1008908577555464250) (lf 135252279607446) (lf 135252279607446)) (node (lf 122610379350171) (lf 1022425977399590938) (lf 122610379350171) (lf 122610379350171)) (node (lf 66527500640313) (lf 7305649321597894688782) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1204363) (lf 3342661) (lf 7231916391796985692180) (lf 1204363)) (node (lf 10847144907794593103878) (lf 117653516222492) (lf 122060286918718) (lf 10847144907794593103878)) (node (lf 1035937878814244998) (lf 1026940568519524430) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 4353927054535982596166) (lf 124809066807384) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 11476885643) (lf 918829990421299246) (lf 972859988790198294) (lf 11476885643)) (node (lf 103915728511117) (lf 8855464070661142249516) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 1008926171352268890) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056395) (lf 990874390789013516) (lf 2056395) (lf 2056395))) (node (node (lf 12013756563) (lf 131948912164871) (lf 7231916398394055458848) (lf 12013756563)) (node (lf 3959840803) (lf 1144009971320422446) (lf 3959840803) (lf 3959840803)) (node (lf 122610110881943) (lf 1022435872199081998) (lf 122610110881943) (lf 122610110881943)) (node (lf 974931) (lf 5903624714399380570126) (lf 974931) (lf 974931))) (node (node (lf 18143888236565) (lf 1144040758115811430) (lf 999917875538624548) (lf 18143888236565)) (node (lf 279255615845777434) (lf 8265123232001670463546) (lf 279255615845777434) (lf 279255615845777434)) (node (lf 123710025195735) (lf 1022424878290599968) (lf 123710025195735) (lf 123710025195735)) (node (lf 1148555360443678942) (lf 103363622977550) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 122887) (lf 3211625) (lf 120956211675156) (lf 122887)) (node (lf 7046766629) (lf 1080983764853276700) (lf 999917877820325958) (lf 7046766629)) (node (lf 14027399367) (lf 139646433427534) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 1022431477776384068) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 1144009971319816199) (lf 720660606935629850) (lf 774698310208405636)) (node (lf 34637904994343) (lf 9371756733043346669614) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434513) (lf 1035951067651424352) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177933) (lf 6493974566855176880140) (lf 16175177933) (lf 16175177933))) (node (node (lf 98966046916740) (lf 139646903238740) (lf 120958896832544) (lf 98966046916740)) (node (lf 522448346657734692) (lf 1080962874132299828) (lf 522448346657734692) (lf 522448346657734692)) (node (lf 53332287348821) (lf 1022424877485293588) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056371) (lf 675618013592076302) (lf 2056371) (lf 2056371))) (node (node (lf 4228079631) (lf 963864884028997660) (lf 936852088397889584) (lf 4228079631)) (node (lf 8523341871) (lf 1144016568390189114) (lf 8523341871) (lf 8523341871)) (node (lf 15101321437) (lf 124805576114212) (lf 15101321437) (lf 15101321437)) (node (lf 3244301) (lf 999913476015652878) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335897) (lf 9060335644) (lf 7231817313704694988822) (lf 335897)) (node (lf 3154485291) (lf 1144046255204073500) (lf 3154485291) (lf 3154485291)) (node (lf 6107521091) (lf 123153356161108) (lf 6107521091) (lf 6107521091)) (node (lf 108807751456828358694338600) (lf 124809335472216) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2214731791) (lf 981886982408585274) (lf 7969822186842263846938) (lf 2214731791)) (node (lf 792729753094504590) (lf 1035923578652573742) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1080987069898621072) (lf 1022395190134030348) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175194343) (lf 792710504392294412) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214797333) (lf 119855693889626) (lf 999907979665391648) (lf 2214797333)) (node (lf 6936804533563976614036) (lf 1026919679140855860) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048137830297449857048) (lf 1022424877619511318) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16443547829) (lf 990876589946519566) (lf 16443547829) (lf 16443547829))) (node (node (lf 11208532131) (lf 1035926877187244060) (lf 972880885953790008) (lf 11208532131)) (node (lf 13624713411) (lf 8855401037858544992332) (lf 13624713411) (lf 13624713411)) (node (lf 15101272225) (lf 124809335062566) (lf 15101272225) (lf 15101272225)) (node (lf 3326231) (lf 6493947549655459119124) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286739) (lf 3211577) (lf 8560009907512451268628) (lf 286739)) (node (lf 125906229469349) (lf 1080976068271767580) (lf 120960239239248) (lf 125906229469349)) (node (lf 1026932878448541828) (lf 119852807913550) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134705812644037) (lf 1022435875017654328) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1006739467) (lf 94566926106668) (lf 990888685111476246) (lf 1006739467)) (node (lf 59926403915789) (lf 8855401020266358947884) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 8486529212276024311894) (lf 112713566560397) (lf 112713566560397)) (node (lf 495455339215929386) (lf 6124985642184786214924) (lf 495455339215929386) (lf 495455339215929386))) (node (node (lf 1204243) (lf 1080976069815566412) (lf 6789140497428692369440) (lf 1204243)) (node (lf 16174686383) (lf 8855446057362144362542) (lf 16174686383) (lf 16174686383)) (node (lf 522465940991410196) (lf 1022399588314824718) (lf 522465940991410196) (lf 522465940991410196)) (node (lf 16175177961) (lf 1044912086343729164) (lf 16175177961) (lf 16175177961))) (node (node (lf 3959644179) (lf 1080989263955099748) (lf 846777896021721124) (lf 3959644179)) (node (lf 1405154423310975000) (lf 1144016568389845050) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610245001371) (lf 138003474497562) (lf 122610245001371) (lf 122610245001371)) (node (lf 4464643554372395663416) (lf 7305658328797149446158) (lf 4464643554372395663416) (lf 4464643554372395663416)))) (node (node (node (lf 1597587) (lf 3293511) (lf 8560081965106489327636) (lf 1597587)) (node (lf 11745419427) (lf 126450682986524) (lf 7969885260326791331908) (lf 11745419427)) (node (lf 1646665) (lf 1035951066443415630) (lf 1646665) (lf 1646665)) (node (lf 4353927053985891008550) (lf 14899708003) (lf 4353927053985891008550) (lf 4353927053985891008550))) (node (node (lf 15944059559947) (lf 963865983540641797) (lf 999906879482658838) (lf 15944059559947)) (node (lf 130304812884133) (lf 1035922480349102124) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 9371972930014716657754) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 6125012663782550487052) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509587) (lf 139646433083399) (lf 999895885037305888) (lf 46731190509587)) (node (lf 12550840499) (lf 918833285265195060) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631447) (lf 124809469083662) (lf 122609976631447) (lf 122609976631447)) (node (lf 531488534281470002) (lf 846758103335731214) (lf 531488534281470002) (lf 531488534281470002))) (node (node (lf 17594132414484) (lf 131949449314311) (lf 999895885439959078) (lf 17594132414484)) (node (lf 1126003273486450842) (lf 8486511182484352008250) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123160269373654) (lf 1022435873407041568) (lf 123160269373654) (lf 123160269373654)) (node (lf 17047617760) (lf 936826793187852302) (lf 17047617760) (lf 17047617760)))) (node (node (node (lf 1171591) (lf 3285391) (lf 990900779605344276) (lf 1171591)) (node (lf 11342766245) (lf 1035951066443415580) (lf 999917878491414608) (lf 11342766245)) (node (lf 14564270277) (lf 1035945568885194836) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498665) (lf 1044959921273897028) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828891648401540) (lf 981883683739484212) (lf 7969714100451206758426) (lf 918828891648401540)) (node (lf 34637770711055) (lf 8412553062806469427246) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901283135817486237712) (lf 1144037459111116896) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 15906480301) (lf 7674566187574735667212) (lf 15906480301) (lf 15906480301))) (node (node (lf 5838659603) (lf 1026938371845161046) (lf 972865486348337184) (lf 5838659603)) (node (lf 101716973740197) (lf 8486466143189543338036) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882121) (lf 1022435872601735188) (lf 66526426882121) (lf 66526426882121)) (node (lf 9224480056518695862450) (lf 7969669057857863204878) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1318945) (lf 1144008871808172060) (lf 1044938479454978096) (lf 1318945)) (node (lf 1548473) (lf 112158239735884) (lf 1548473) (lf 1548473)) (node (lf 123710025179297) (lf 1022431475628900388) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211535) (lf 1044956069359321102) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1187975) (lf 123154362794012) (lf 999883789738131478) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 9371729710346070769708) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698520779) (lf 125352379449428) (lf 14698520779) (lf 14698520779)) (node (lf 128108608659625) (lf 15235530972) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3288473613) (lf 1144016568389681157) (lf 972880883940524058) (lf 3288473613)) (node (lf 1071953480082833550) (lf 963865983540953134) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6107603027) (lf 1022405085738827788) (lf 6107603027) (lf 6107603027)) (node (lf 16040911023) (lf 990888684440387596) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972959257) (lf 1144034161180262490) (lf 999913477223612448) (lf 5972959257)) (node (lf 9002857884217955877012) (lf 9371981916323250487348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627905540248) (lf 124809334931478) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147495) (lf 6789122473134578204686) (lf 8121147495) (lf 8121147495))) (node (node (lf 8338730055520019054755) (lf 918836583665713180) (lf 122058139222072) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 981896877006602316) (lf 14161633475) (lf 14161633475)) (node (lf 827491) (lf 124807187660848) (lf 827491) (lf 827491)) (node (lf 3195173) (lf 7305604288900155785236) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3326265) (lf 7231862348601457147924) (lf 1138821)) (node (lf 8412526037914533249156) (lf 117653516173340) (lf 14899970236) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 8053751886) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705543946405) (lf 12617277502) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1812062219) (lf 1035922481221517356) (lf 7969822184643240591382) (lf 1812062219)) (node (lf 97318390292645) (lf 8412697176895033917484) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 8855473100950141190230) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 666609714825691148) (lf 1941707) (lf 1941707))) (node (node (lf 3422773267) (lf 9060384846) (lf 6494001599448057430048) (lf 3422773267)) (node (lf 16174686381) (lf 8855464071760653877294) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 1022413881966198798) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175177905) (lf 990900779068473356) (lf 16175177905) (lf 16175177905))) (node (node (lf 120409073868947) (lf 1144039658604183652) (lf 972880884611612708) (lf 120409073868947)) (node (lf 1515701) (lf 1035930175722389562) (lf 1515701) (lf 1515701)) (node (lf 9224362949183415074970) (lf 1022407286104293408) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056379) (lf 846773496498749454) (lf 2056379) (lf 2056379)))) (node (node (node (lf 172037) (lf 3244369) (lf 999900282278576148) (lf 172037)) (node (lf 8486285992611741450374) (lf 1008923970718318620) (lf 999913479639531588) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 1035953265466703950) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288167) (lf 124807723647038) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 42334217707533) (lf 1026916379263352839) (lf 999913476552523798) (lf 42334217707533)) (node (lf 8707709976289488486564) (lf 1144008871808794668) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 495439944778039310) (lf 1080983765390327898) (lf 495439944778039310) (lf 495439944778039310)) (node (lf 7584194605) (lf 693631312589963276) (lf 7584194605) (lf 7584194605))) (node (node (lf 83417800140907063963435012) (lf 123151745449991) (lf 7674674284960909033504) (lf 83417800140907063963435012)) (node (lf 1466531) (lf 9371864822732938641460) (lf 1466531) (lf 1466531)) (node (lf 135804116066455) (lf 1022405086275698708) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007251) (lf 7969660050658608447502) (lf 2007251) (lf 2007251))) (node (node (lf 2214813719) (lf 1144046255204073479) (lf 846777896827027504) (lf 2214813719)) (node (lf 12685107381) (lf 8486529196882861523002) (lf 12685107381) (lf 12685107381)) (node (lf 139652943790294) (lf 124809469231136) (lf 139652943790294) (lf 139652943790294)) (node (lf 3293443) (lf 1044913185855356942) (lf 3293443) (lf 3293443)))) (node (node (node (lf 139271) (lf 95666571690012) (lf 999917874464882708) (lf 139271)) (node (lf 11879653541) (lf 1035953265466703900) (lf 1044957173300133968) (lf 11879653541)) (node (lf 15638143177) (lf 1008926169741606996) (lf 15638143177) (lf 15638143177)) (node (lf 66527500755017) (lf 124809469542470) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5301985295) (lf 98964099989509) (lf 6789140494130157486106) (lf 5301985295)) (node (lf 4058562945234340462606) (lf 918829986730311726) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 132506252353741) (lf 1080989262948466788) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211023) (lf 8560009903114404757516) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429659287) (lf 1080981567373705302) (lf 7305793446681575456800) (lf 14429659287)) (node (lf 103916265447573) (lf 981883682867068980) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287332377) (lf 1044959918052671508) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121131093) (lf 5903651735997144842254) (lf 8121131093) (lf 8121131093))) (node (node (lf 6509830169) (lf 1008901980485435420) (lf 7969930285327948841008) (lf 6509830169)) (node (lf 12416589985) (lf 1008918473160163404) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961617) (lf 1044959919126413348) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195157) (lf 846759203250028564) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187973) (lf 131948911755269) (lf 720658407912374294) (lf 1187973)) (node (lf 11611234443) (lf 9371756731943835041836) (lf 11611234443) (lf 11611234443)) (node (lf 981896882577490058) (lf 1144040757645852756) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1080992019110461640) (lf 5682236762817187397644) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5436219409) (lf 112159246368844) (lf 936833390257618970) (lf 5436219409)) (node (lf 62125695688745) (lf 1080959575597416494) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698602707) (lf 1022418279878557708) (lf 14698602707) (lf 14698602707)) (node (lf 62129856716849) (lf 7231952416195958210572) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416393367) (lf 1080987064797626464) (lf 8560262115688654241824) (lf 12416393367)) (node (lf 16577405095) (lf 918836583800078394) (lf 16577405095) (lf 16577405095)) (node (lf 123159866572952) (lf 1022405086678351898) (lf 123159866572952) (lf 123159866572952)) (node (lf 7986798679) (lf 7305631307199385174030) (lf 7986798679) (lf 7986798679))) (node (node (lf 29140078370853) (lf 1008908577555300380) (lf 1044957171689521208) (lf 29140078370853)) (node (lf 46734412161093) (lf 9371954907919625748556) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876195) (lf 1022425978875985968) (lf 1876195) (lf 1876195)) (node (lf 3162407) (lf 999883789603913748) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 990883187419037716) (lf 1138823)) (node (lf 10846892702916925472774) (lf 126450682937372) (lf 122059078811710) (lf 10846892702916925472774)) (node (lf 98531217821735768226848774) (lf 1035945568885194830) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003056068993060733092) (lf 124807858847814) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624254603) (lf 94566926450732) (lf 120958896750614) (lf 13624254603)) (node (lf 103915460059277) (lf 8486511174787770613804) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960629901) (lf 9372026971011221946454) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958091) (lf 990873291277369356) (lf 1958091) (lf 1958091))) (node (node (lf 14161191059) (lf 125353251864654) (lf 8560036935707285307424) (lf 14161191059)) (node (lf 8855234388183685070992) (lf 1035923579860729902) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441748167) (lf 124804099719182) (lf 119311441748167) (lf 119311441748167)) (node (lf 132506789224625) (lf 999917873928011788) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119859250946194) (lf 1080990361923141639) (lf 122056797044772) (lf 119859250946194)) (node (lf 34088820293674) (lf 8265105217603160948794) (lf 34088820293674) (lf 34088820293674)) (node (lf 15034196186) (lf 1022418281220735008) (lf 15034196186) (lf 15034196186)) (node (lf 8523792446) (lf 828740400922951694) (lf 8523792446) (lf 8523792446)))) (node (node (node (lf 1220741) (lf 3211609) (lf 120958896734228) (lf 1220741)) (node (lf 3825541159) (lf 117655797940252) (lf 122060556238916) (lf 3825541159)) (node (lf 5973352521) (lf 126451891093582) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394310) (lf 124809065988158) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017446539126980612) (lf 1080959575597105159) (lf 6125039693076896153626) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 8043591159733843034158) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434573) (lf 8855464099248444571744) (lf 62127843434573) (lf 62127843434573)) (node (lf 893005) (lf 990876589812301836) (lf 893005) (lf 893005))) (node (node (lf 99516071190675) (lf 8053751813) (lf 8560118000500578123808) (lf 99516071190675)) (node (lf 1482805) (lf 963869282075836468) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 1022418280415428628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023635) (lf 5903633721598635327502) (lf 2023635) (lf 2023635))) (node (node (lf 4228128791) (lf 139646433427463) (lf 8560118009296671146032) (lf 4228128791)) (node (lf 103916332548268) (lf 1035930176930496570) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510280736) (lf 1022413883442593828) (lf 6510280736) (lf 6510280736)) (node (lf 3260681) (lf 990900779202691086) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204805) (lf 102258473926661) (lf 5903651740395191353366) (lf 204805)) (node (lf 15637815465) (lf 1080990361923141660) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 1144034160575987796) (lf 6107537483) (lf 6107537483)) (node (lf 66527500738633) (lf 124809335406672) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95667176464518) (lf 1144013270325116980) (lf 792718200973688858) (lf 95667176464518)) (node (lf 131403519221927) (lf 9371864819434403758126) (lf 131403519221927) (lf 131403519221927)) (node (lf 1080987069898653896) (lf 9372026979807314968678) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7449927727) (lf 999889286625263628) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910037) (lf 1144031962022789206) (lf 999906880153747488) (lf 1677910037)) (node (lf 103915996881045) (lf 1008905280631341108) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769369) (lf 1022408384944848918) (lf 66526963769369) (lf 66526963769369)) (node (lf 958517) (lf 693632412101591054) (lf 958517) (lf 958517))) (node (node (lf 123156108083344) (lf 98961281417244) (lf 999917876343930928) (lf 123156108083344)) (node (lf 103366442483872) (lf 112158239785036) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709890896033) (lf 1022424878693253158) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162391) (lf 999881590580625428) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253521) (lf 9060679708) (lf 7969714098252183502870) (lf 1253521)) (node (lf 12550758563) (lf 963864884029325356) (lf 12550758563) (lf 12550758563)) (node (lf 59928820162573) (lf 8265123247394833252438) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992019110232232) (lf 846754804666581004) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14026940559) (lf 981896874993221639) (lf 990900780007997466) (lf 14026940559)) (node (lf 11216124826914795126824) (lf 8855401021365870575662) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14698569875) (lf 1022424876948422668) (lf 14698569875) (lf 14698569875)) (node (lf 508967238281003056) (lf 936852085981970444) (lf 508967238281003056) (lf 508967238281003056))) (node (node (lf 14563877013) (lf 1144037459110920197) (lf 846768000416923684) (lf 14563877013)) (node (lf 101167016493206) (lf 8855355991966666555450) (lf 101167016493206) (lf 101167016493206)) (node (lf 6107512858) (lf 103364428587034) (lf 6107512858) (lf 6107512858)) (node (lf 16577781975) (lf 999887087736193038) (lf 16577781975) (lf 16577781975))) (node (node (lf 88253503491431971867082756) (lf 1144016568389681180) (lf 14765490238) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 9371972922318135263308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 124809335144496) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 6493974571253223391252) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p37780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dd21dac3b516ae237497d53198dfe0bcc17443b5876a2cac97cd2f925e14c1e27a857ca5f71a54348925ea5e306542bf43b58d320ed45ab8b3d08c615fc34c83b5260e2d5a1dac3b526324ce45ba92fb11bb16a45af8b3d11ba4bc42e048dd898612f45b886c716690ed699c8b7525f616b45a88b3d0f2e23742fc85fb0e962db42168417076a161c72a5319a6c64ce45ba92fb0b5a2d4459e85a916be1e5c46e88d926322b1406b93710d5a1ba43768b7116da130c20b84b6a6e34bec99c8b75167a16a45af845b08de2cd49b7c4bd09694c663cb86f126314d8e99c8b75167a1b5c3d48b70a6331ab42c7847508e64c641da52f78be24bda99cd35b158a4d8c348827b0f2e0cd41d6936d16da08d43c0933905d14db63b986db0f354da607e80dca6c74d8c9b4531986764c629b5c6a30e92165a9b4d35b158a4d9e13d9310a6cb105c3135363830e4d6c562827b25f61e5c46e88d9262a2d5c2c78199032e4c4c35686d10dde2db49b0c7730f354d7e05c83fd090d4d762998388a6b71b8c1e387a08d3b0cd434e535988a2022a9abc7bf00d949963cb86ab04fe0a04932481190a2204240ac84510294d2e27a851aa67b18e433e533987960e02993c6eb0d594c8e3cb874d06760cf49918598a5f71e5c46e88d926962d5c9ab92fb076a1d3419d833d264e166297dd34b16ae4ce497d859b166a17742f085d913d6236446d88d7030e066499e87ad07720f4c1e78b7114ea033405c81b31daa3bc477d8f1f1e36059c07a82f9087e4ba299ed33d24014d5e99c934b16ae4bec2cd8b3513d61e5c46e88d90d5609d413f828114ea033493180b907563c1297dd34b16ae1e5c46e88d925f61aac13f82810b2a16440cb930d89fa00ca97dd33926962d5c3cb88dd11b24d549ab83ad261a164439f87ab0f5a0f3c5ba8b7125f60e02986c79711b223749a58b5726aa4d5c1d6933908de2cf459a87ad07722dc49868a74a6af1e5c3a6833b264a16429aac7970b261d341da5353897e1c029a5d34b266b4cd45ba53518f2e09ec1d8534f84f61ab29a6d31f0d594d2e3d59338a6931eac5ba53158afe15f43449314a5271e5c0cc847525264d1e3cb828103320eca9a2c083010e077a9a1c0d716794cee37087a0a6732d7c99c933aa683035c7bf533f81ae3ed299cd2f116be236c46b933d07aa0f4c1e7913d267244ba99ec79724da2b141e38b75066a1a7492f526d8f2e49b299dcb5f13d607548a983d524014ce612485c10b7e03dc21f817125cf01b49738394a66f04840ce5335a5062cf2999c6c90f5d49a62a3851a8ae31e5c934456d8ada021c2b853318f2e0ed22a0c79724bd14ee2a0873f0a754cbe3b9932d8db61e72317c5f10c5d4cae12a824f0c354ca62fc85fd046d4c9e23a9322a64b02a40cb932388e600ca990c27524ed4c7e238846d00654c76017819ca6370ee493b5319867a00ca97dc6d50f361e843b98b6d046a4bea98bc6490c514c56393879aa62717ec2fe8032a6231e5c19a83b4a61f1dd43cd530d93d64c2e35b84bf08ba02e424253098d9e4b12983c18b13d54c1636a879ca6071b2c35653018daa1e6a97fc27b05d94bf62fb86cd25894bee1e38ac4a5f3118c59e42d184ce0bd416852f7882e18ba34ec6a10d3a0eb297ac317056d4bce2768518a5e307544f552ef88c615ea976c4c30b814bae07080df004e01fc0ad52e9872601b4973c8130f7f213c3df52e586721d3c0928382a5c70f9421352e180a618cc16f823686e3010412781e7042d0d9e1b3873906e1031e01e82a7018d4b7e27b8592823f047c08e874ea5bb0cbc1d652db8f06056a96cc32d0705050601f832d06720502930c78124c14b5e3a0874d0a7145de8bb9121049a44c28bbc249049644fa8b8d17122ee11048b55171888610fc8b85163886a10fc8b152d5807e05f404552d38bf218ec35652d183ce085410992cf8ece0daa966c1e704294b2e1b583670ece096c33e516980aa4b2a8b0c05304e209cc11b5157a2ae45a42189160a2af10dc21e9156a5970fac21252c983da0a0a963c445088e1282962c79704ea1ab2961c24b048e4432960c05304a6022a95fc11b02814af688a858722254aee124838ea573046c0be8140a56f1e5495280c9256b09c436792b388de1ab2958c44709cd4abe38d84e8a55b0154225808aa55717e43c987790e9d4aa608d835b02814a9e95280c90d9e0ada952c03d018d1fbe42a87eea5470f5c1e691c080030034001800100da10643dc882990a620a20e6c3c101ae073294ec1fd25394a8622a808aa53f04640a3529d87fa1d8494dc5ef0c0d4a66938868d090d4a5e03f856e89cb13dc3ca859908e6109a26fc4df0106139294ac4bd08ba1212949c74d0b31498e9318598a52347e477e847d23f54a3e25e85c0a51b1e5c13a83b9076149c63619270a5170cbc1b752898a8e16f230cc5f70c314a1e3c1874ea50b1e542378596a5071b84231879b0e4e15ea940c77524ff1b843cd527d84d20e8a93dc1fd026a404a93cc3350e9d49de3cb8335075949ce0ca9272a4eb0624939c3a10e521e7a938c0b9052949be191839ea4db0cd413d83aca4d7114433f43a7832a09ac2be872d074d49a619a83aea4cf13bc2bd52658b2e498e27e84ff006549862fc86ef046a191292fc77d0f4d19e622e8417096119de33b80890cf1) (ReplayFast.packedGroup 6 0x28406e53ed8242066a915c64b24550c36186830b011519e625e8678a7d709ac1d153e981fe037a9f3c5550b794f9608481dea7c706e42e053e18a4615d227ac4f508be15ea9efc59b0b214f76135868ea7b3092497453c784be19ea9ddc3150622022a9dac7570aaa1e229d3c7bb0ff60c129cdc5a709ee16429cac3fd0c054d962a68788a6c7097c33f52eb81fa037a0a7c2670d1d05360a6814f0f621eda968c54b0f11499e22f9266a56f00d49cd43a787820e9a954c04f27b14a9e2fb93baa4c70ce49da4855a7064d8a429c79524c5214602092d0909f00f495b484d807a4a9a425c77726c9139602a84e48cf31b7433c48498be24f1a422c5f1272920ee36493a690730144975483382fa4aa2316c5f10c5918ae2f8862a8c0717bc3014137806e04da313c5f10c4d080601c8200840700e410141ff807207fa200c03b08010ffe01d83fe880700ec20140bf806a02fa05dc035017502f601a80bc818300d406041518092054209dc0370275036602380d88443012c11042238096088a10fc04b043d089e0258226827b00dc09e440580761012102c039040908960258224827300dc09c441b809a106a20ec04d083910660268418883f013420f46298be218a2411c84f10451fce42787f28f93213c3e44805909e2012418c84f10711ed642887b4905b2144424482190a22082413c8511059206e40d8826903f206c426480b903620ea403c81b10610cae422832a8fff211442547fb908a201a3fbc8450ff51fd642287f484df215413747b390aa1eca3e1c855103d1ec642987b08f83214c3fb446b906611aa195c80b065509be3ff826e80db1f0c03647bb8f8201b23dcc7bb00d91ede3dc806c802b1edc00a47b58f6a00523d9c7b300294f6e1fe86bb0ec2121c05682bd03e24a6a98bc6d30be24c5a302c5ef0c094a76361929ca78701549e153c1809e4f029dbc5fb276d4da60279368a73317e49cc526f8d8e49ba9b8c05526e14dd61389374a5b7014496d52e184a24b82063c103018d4cae2fb932aa5c7015497152df8f2a4b7a96ec79725b94b3612792cca57300fc95c52bf807e4afa11bc053046d10a602a8428885b0154216442780aa109a212c055084910ae02a842a8f4f1e4c3d3525f8f26497a10ac041042916563ca85948b271e542c945998f2a16622c8c7950b21165e3ca8596819b00f406640c9807a03220f7c5fd03dd0fc62fd83f0828f00fc0a34143807e050a070c04f01c119162fc8644a53f00fc94f415b80a2056a06fc04f01bd036e02780da81bb013c06e40cb807a032a067c03d019d051601f8144829300fc0a4461b8bee186a30fc5f70c3d190e2fc86428c8317e4320463f8bf218fa109c0410425086e020821a842f010410b421980820862205c043081510260218408881f010c207440d80861032208c04308210eb63cb83ac875f1e5c1d743b18f2e0ec21d9c797076518762fb861c8c4317dc31053c5809e4f129d0c6c927414dae3ca936aa653014c99447b18f6200529ecc0db01464f5e05286aca7ab01b409b87d70f754f4e2c3819e87db10a42fd83ed0e9d4f463a7812b27954f3e352828104fe1d3c9e6c4f909f600ca9e5c6a52795159e0b5803b0acd4f2e35180ab26254f261f78477004e14029e3c6db0c514f1607f93c0a7870fac21353c1814a037216cc2d907014efe35e81fd05214ef602a853aa77717f4352821705714dbe22e936ea773457430091129e173c2c82381ad22a14ede224844f07e13afe0d381ad1d7d4ed69c1802d024208dc1c453b3a0b206b479053b1a22a40341a2913ca1933ed491184af243d41e67ab8e7903563c9a7bacf7520f2070c86453afa1a242040e18f7ca75b007c010819ca757105c92453a984d64e961e193a4a74f0c5c15f53a58dc6235a937c03d0086135c25550bf88c6499a825c1ab1aed3ff68608fff03563b1a787c26b24dd3b1685f8ec503563ff2765d04b1e1e06b48aa4eb59d6a3b2c0d590c49d6b069c0d68eb48acf141c2b353a3843a0ba29d0c03d00820c2413882b8a73f07f46e2539d847637a29c6d38d00d94e6e036938d01814e663738640a72f0cd41c053958db6189a3dec8510f7a01b29c9c4d126ef4ddc03653918eb61ae42f7836d03e218129c7c17701151f7e42987de8acf159c09c883f907e1f5e42a87d68acf10ec2b3538d8f8a1eea9c5c7eb03b94e260b692e8a70f0c0c1c993859022200a26ec4dd01154e0e028805307111f3642987cc906b20d43e2c8550f894e060c1810701154dfe028805307094df6084808a92e71e542cf497192e225cc045537b8ace1efe03687bf10814de603684d326ef1ef4428883686330c6404547f190a21fc24cdc9971336022a0d0c1850115067e0d08027033d4dd618493738dd60bb29b8c4f707da10929b1c389070204840bb815aa5f707542e048dd867a0cec98f48db860e0ba21dac30705d902ce1da8b750d5e02cc53a86cd0d921b3c5b38b71166a1b545a483fd11ba1a3424084bf1679235e3ce86078e520e7a059c3b516ea4ce459582690d5e236c46b8b490eba237434486870daa1b6c3708b710d8e1b1459a8b6707fa12043018607090e03c4220824703ea02cc33488491096214442288370f821edc268806d0aae142427884f3002923761da8b7526722cac46e8729078a0e7a46ec3b50f36)) (q (ReplayFast.packedGroup 6 0x274e4ea89dd13b61db493f89d2909717c442549d593aa1ea44ec55b383923dc2ad8c17502b556be3a685830b1a499499853658ee24d929f1c4c308c61b5c25a93e30afd56b631387890826151429c55ab8b5a1e9aaa6c7792a99569636b85f10ca2212a4ead5a513ba1eac4eb89d50986274a4eac9d713aa16f42aa89daa647166423a9322ab5313dc29c538b8f7a4e2aad3c65b0f115696980876d13b5568e1198032a4f31e5c93c531b84ea4c6a108c767042256861de8368ab3f08dc1c0559d8b4e4f7aacdc0ef05fa02ecaccc7c51001565e3ce868b073d141639783490a0a1e32acac7930efa54caac9c269073d564632382f30dfd563e3c0874e862b0adc15e8315019156362d38538ab170cbcac5534788de4d1c25484a1020a4a92ac5d28b06d205f40a1558984221b3415b55878cb6180aac2c14b25b151e63cb9478ab0700b4013815529c9560608f9568aaff0b3c10f557d868a07faabdc12502461d3aabcc0eb017a1f1c41384af083155de13c82312aeb1bbc17455738336518406d5571aac61edaab7c1790a56056aab6c5070957044409d44a38d221a7c252449f89561a5c2514491893e1244356556b826e0e3c40a87daaa8f10c41f081392a8e0ffaab4c17b0285559e17294868443189411055658c4a088aab1c7c1043e558616080daaabf00d407887b68a5318d42948428aab303b401a804902221ee43eb9558aabb1a6435584a6aab7060407d9358aab306b409c55578226069c09c555586b60512aa9c7670c411f9e40387e6aaa3141c1f083feaa9f013402490b2aa9b1bb43d343018f761fec18047cb87fe206c3e5554b810a15d2aa4c6910d3e129a53fd5490aaa153453f5549950a151c54854878d9e521aaa3c81b0fb955160c18574aa87022404084e6aa831acc37f553f886e1ef2a9ec7810dde08d4320449b8d2e1aac15b4387891a126c356437f870e1d041bf553b82d6044428b8150aa730e443258202aa6f049c3a75535822204e2a99c32d0e9d54c60f58216aa5f184410b552d8c261a02a95c137001602eaa94c5e30aed549e288856eaa4b046c0a1552386f20dcc3a755218c261032a8fc4930811547608981ab0271546e04d80c8aa33029c0ce55178406545611187c10fd9544e3fa87daaa231f7c0a8550f87ca1022a86c3390065542e38d84e6aa13023c06c55078c1e1032a82c09901f20372a81c74b0e7a0e12a80c09d020a0322a7fc257042d53f612c8214a6b3010c9ac4d49806e00ec6a454fb81324a92a7cc4f70a7953de07480e7225153d607a80eb1ed953ce01b803b0072405aa78c7810c8953be21f8e62a9db078411154eb8f761ffe3ff866aa9d3333c3258cc2a3bb44b48ee85bb23b1539e3ab8759169553969e6853ca83b1d7ca0e54e38e8253863a6853ca9bf103425254dd83c207faa6dc2a304295366209851ca92b171ca4a87aea9af1e5c19a9286a9ab05fc0a454d38106077aa68c1bb03650c9619281f30695533e08080cea99b03ec06f54cb81360672a64c0a103395316371879c9ee7070c7b954958b8e167c2d687a3298a53240ea8a3d14ca1d4ca4a8a30a98b5314a64cc8919961d4c63294958ee213b42a594950a35531e19a8382a92b1e340a5833529295316a6294b30b7d53166288c9d298715542df54c18eee4bdaa5fc6bb28f552f613d9330a977117c24354b7a6ae52daa5cc1290a0200ac0ce54b79082158aa5ad4b318a2155464e54b38a9a151c63c54b1a79e0eb2a57c235071120d641a80bea95b04840ad54aba4c608dc014819ca9532e2c25e8b7ea94f02e40d954a58eda1e7aa51c0b9294304d40d9549f88ae1a02a4ec13514cd1d8e0fe87630c09526e0ca947ca9330f1c3cf549789de5092967c397065a4b3aa1ec3b9287952561c58382a9271dbc3975491866e08daa47c5c70b3d523613882baa91709c417654898ece1d3aa43c2710d5952160ca83a4a9070f6c1c154818d721b04553547f831651f6277857ca8f70ff494d4b33966612f459d5479865e4f3c96e44b988c61b9425c547787521d3aa3ac77f0e9d51ce36594718ece1862a37c099006551b637887a6a8d7152c28d54698a961422a33c54b269551963608290829f1b940a754638c8e1902a30c27b28510b5606b86e505a9517e0db81bb214d517604480850aed49a62769268a8b71aac15d545982021292a2bc081010a077aa2ac08308151a1e343879aa8a706241d05451865e0daaa27c4bb0b81513615786aca81713b4a05544b842251263668620a88f1b2c206544584d2510e19183a4a88313b4284543f878a49d2a1ec275075950ee197874e86871cbc28583430f1950e6220824d286f4ddc26754258eda5092a1ac0a301c150ce13a9428a8630274952542f840e0adaa16c4ef28494f7e23793dea857151c2df5429876e4b72a12d4250af5509e0dd85bea84b1a243cd54238c8e104c31f54218dde18faa0fc1eb0425507609a850ca83703fc176541987ca1092a0bc4bd0b7950560c493eaa8271bb43bc86450c7e095434054118f861002a07c12125b550361ff881b00d9502e2a58518a813028406d540784c219eaa02c7550c961e2aa01c2610cfd50063fd87baa7ff05f40a253fd84f60eb29fdc0a101c14fe608f8144a7ef1eec3fd8302a7eb192c9cac6bb27294fce0c5857ca7e305443ef87b6a7df) (q (ReplayFast.packedGroup 6 0x5c041b3802d02460dac3b38215050a00bcb8591cf2a42470c8db833f2046048486e8153238220d40dd9122906b08fc8d6933d238a08e4b8180210032022c34096b101f6042437a8ee51f2e471c2578834ae035c2c8e79701047237bc6f883750f0246b4b7d823b23095c3608092a4ae035c048e7970b84820934b83d1ad06ea46dab80c33f0232408c03580670472043c0138def1be25c1cabd87672e0219f2b84c0dd1f2d5c1e08c81232e0b1cc41bc836aae0701ac033810f004e5c06041844b08aa115c22891c5238e47248e1850702761f6441195512dff11e423e96fd81923b92b7dc125005a55ec1a7952eadf306f40dc908b02424372b7bc5072deb10248e15489865a5222b79c3e5088a1022b78c0f108fa02f2b77c7872dd55bb604880bcadd70f6c8db56e988661062b73c26101155b96abd815aadc71fa40ee56e1837a5b7ea828f96adbb026407c80c8adb7096c95656d981362132b6bc11b2d2154fe026953eadab0064010808aada7005c00f808aada3047c0a1434f86ba0d3c3a7552b8f8a54aab67c07f010615daa93c04902be1edc3ef952702a15b3608484e0ad97174cafb56c987ce102ab63c4532d8b148c21256c3893a1022a06c04d07c25032957c4550bba4abab60c34f042d5afe130867caaaf059caab56bd813a027c35656bb8a4e5ad2a90c4512a41574e12795d2ace700dcb3956b9806e05ac21f9672ad6f023c23e80bead6b05e4a5656b381f24a92b58c03d0202022a41ac43901d611f40478835099d0b8621883e108320ffc3e1882a85b70b6c17086acad5f10bc041881d2aa211e406456ad820a123404f80caad57044c1a28136ad530a3405f56a7810a021c31c867ead4b08fc1c756a3889618e49e1552d88a254b2b50c61106e15a7e0bc852702b55a76025969b8f7620541c756998fee088ab4bc083010210340188216ad2b14bc092815aad2709141c7569182fe050a94bc083252d5a3e11d81e104055a3607f84530a56036ca9e842aad171b1c254568981460b6c06d5419888a5062950c10b25415a1e16e82370052036ab42c03b08764d5ab41c5171ae938ee71f85bb1c755a060509312acff362c2dd8d88acfb16ec707565facbe3812b3dc0e71a4959e637d8daaac03141cb0056559a6e05ac6d756318ca231aa5b2c5f916ca58c41fe8c0716cf19246014b658cb6192c60083fd18e52d8e2fb85f916c62d9c3288b64a73b595472784391cc536f66de939d1bad59de38e8676aceb05bc0b38d4eace74d5c3ec81389bd303e46f44d819b0206a467d5671808200f415e566f804e050ab2ed3570f0e5972b36c0ed2cd7024405d54ff8bee17f4a7f566982fe15dab33c14306d55996b30836aacc71cf43a59661870658b60b9811902852db6b168b6cacbf350c1a28dc4acbb204c1c8565ba74e01346d456599c4616ec7135657893203226dec247048236f2b2ac441087a391ab29cd43034e360209ec13d0f71594607680f51a0554ae3eb952a827b1f5c09e4a0b941a192c5055635893a103a648d635192619446484c4d989a314ab27c0370076351ab26ccfb035a350ab25c01f00de0322b24c35b2be9591e73185bb1cd959161cb95f49bd3026406d43018df60c026eccdd91c0208f46f44dd9849609046ec485d88922172b21cdb72c8339842dd8e6aac7f353c2dd8d4cac7b069c6c8563b9b4e069c6c256399cbe58de37d8dfeac6b17dc2fc8c8f1932196c64b56058bee17e4b02563382f60522b18c5f70bf231e4b17cc6f0c9231d25eccbdf17b6192c5ec561d8236051ab02d6052c3a194432d8a56ac5b19245b855f58bee17f4afa4cbf9c221e1c7334cbd997e32f432d8cc4997f192c3288cbeac57009c06456299afa35e41a28d34ac4f18046d3562590461f8a6b4c04d009235a2b11c02702895886517864b145931362fb85f9189e192c626561f8e7a1d242fc85fb084e14fab0ec5f70bf2297c3258a58ac3736ccb0cce5f0b76399ab0bc5f70bfa096c10b561584b60ae2b09cda70a0e36bab08c5f70bf6103242ec5f90bf6148c214430185920c0242cc85910ba022ab07c493089a102ab06c2550701582e0ba8382a6ff1cf43a5937eabdf00fcaf756098e7a1d2c1c156079bae355c1a28e14ac0b17dc2fc8a5b14ca1924530560382fa0522b00c5f70bf228c45178649145957fe2fb85f913d2279c32489e4abfb57cc4f055fb9a0e06b46a95401a8020bf2afcc37105d157de08284e0abeb096410b55f39b3e365c1a28d36abe3395c73585171ae157be08d809b262557b6231857eabd7115438f95e98216139aaf3c6d52bcb1db43ce533d88964cf23dfc7bf0ac1578e3dd881525755786348869905d9205e333881f102e0e4aaefc3712ba657763668618abb70edc2b855d982f214ac2248572a67b095499e49938f0e18044c955d787ca103229bc5310a6e1d3aaeac7e90fae04daae9c1e70425574608192a4ab9f0b3c8d655cd866a572e3c08382ab930cec13f83acab8f188412d861895af132c2618ad6a1b3436476c81ab2025571636782bcab0f1d54ac3519b9e0a466c14691ccab87040c08584a4a8b30424a2c55c1aad2050c0b995bf9efe420c0e49152ab7b03eca04530d8d5609fc9868590ab7711bc2cd8594a6471d3499155b98d5609fc1408852ab6f1ba42a055b588de16424eac2590435) (ReplayFast.packedGroup 6 0x547c21d96f4aa3f408c0699185040a3b9404a828f08f25abc08788352ce610bc01791c92dea10c4b6291c487f311e421785ff07f2102c8e1428fad5e043c41a9673085e04e43ed88150fb21f240108019005e37bc6f880bd001a024404790dd1f2e0484094812721161d3c14791c90a52471421991c701fe022c0c291b7166b0d14b49428f821e20d4b39842f027200dc0178b35238a18d42134095ad5e08140699185204600dc41a810f004200bc6f6951f239205ac28391c32396114420484790926471c078843f26ae1ee43de92b70fb21f1441b828f051604dc05e8345011e02548db8f972ab6448c2dd868f09a61b5c26656af80925d24845551f840a034c8c290232a3e472a296d57b0a5a15caa8fc4572a3e422c0bc973eaa3f057c22b8037021e5d0489180ed2a3e04dc1a291b7030a5abaa8fc04908ae20d401787d926ae5b148e284310866470ca8f91c6ad5f15dc2e291cc840b034c8c29023040a04cc09a96e92e6a3b940d590dd23960484094812721165abcb9d91c92e83176c0c18576ae775abc0248037106a00bc6f78df10a0e5bdc8e18493081a471c2ff860f01e210fc3a793570f721f8c3f7968f235a18dc3c1953b2e4e4712b9ac0270042040406496eb2392141c8e19729893a472ab75c4572e755ba689181a7035a437477281212dc2422aa80c1050932540442655478a0e5bdc24e91c2840b408cb74972121160814b9a42bf81c603d4a8d8499238d081681196e92e42422c069918523960814b6a82bf2a8e472215fc109238e038c0af8049006e20d4087843f26ae1f6409d83452dd5081681180d32dd25c8484597291dca472c0af8049230a00dc41a810f030606048e491b706ce0d1409d87d90fe60afc0ff820529ba004c2ff91ad166a4cf48e24b35886a5d0a15fc835016a02e49ab9685087e470c8e384930bbe2cc42ae8b34856b0ad434c82beae53057c8c28835021e009c01096b102024a940c18181109a0a148e491b7068a04ec3ea87d90fbe1fcca6e91ad22c218e4a9d91c4ae43008409090dd034e06ac8918ee502ea5ac2b74c083085e112c22a845708a247148e391c9238605acb5792ad21155abe22b91c908a2470c22591c507c211548e3842f0106009c28b96af10525ba4b7dc4af2e114ab601b8835004e048486e81ab1dca54140648f9708f25d42069d023006e20d4013802101a6422c09090dd2e425ca489181752df65d0495681ab1dca472cb5881012a0a032424c971b08963e5c23c91c723864714ba8c0eb28195d060ba802f2a42470c28391c92396115caa3c5db0aed4ab681180d321165becba49729224605d4b908835021e009c01080192e8259cc8e180e301164ab422a91c5238e551c07884792df95bee6f78df102d605a48e491b72df65d362969712ae9300bc026804b238a46b40ac844b0c7210a2b94c02f2e52034c845802100325d34ba491c708aa054c04556dfadbe3b92ba4d74d2e42034c845812121ba408cba891c902f2115cba4575181ea069c0b38835021e009cba7c5072ce6011cb84574da046034c845812121ba069c0b39721106a043c017808300fe038cba491c90a0e59cc026974ba38a47342998424ae93034c845973f8ae6149c8e6572181a6422c017842f2e7e4714ba091c308765b1e8e4852b0849034e0179721238a5d048e180d3087610e48e491c72d8e4732ba3c18302125b52069d721238a034cb62c44b255f00bcb6291cc81a75c848e297412386112c81191c901a617fcba385ff0a0e112c0af810f005e4abc202881d0fbe10942888150a55f009c23c80c91dca11f48e592af238d5d1e283815f009200dc41a810f0042038c0369673103610149659735ae5e448a965c07f2d620424772847d238d034eb9091c52e82470c225902302be01240a58037106a00b410b833f066655b43ea87d90f824d5c071974725960dac31186390e6e46b4095822501a65cd2ba3c02d042e112c0178def1be219f431a834f09f61092ba2c0f1238d035628b815f009200dc41a8027005a0f8428397432ada0cfc10b85ff080620743e1882901aa1ee2ba1c517009220d401387d50fb220a49ab80d58832038c06a9708ae435c84b9fc4312e82470ab90d02302be00dcb9f91c92e82470cb9083e108ae012441a810f0042006428881510fce1f843f186230f864d5c071808b030615ac891867d01da03d42ff8ee5238e100423c95f68fcf05443f3841cae8300bca90573f805a00bcb94953b0fc21f5c0af96252ada17fc19f8216ad5f057c0248835004e115422891c72386557cb578ee4ae7b046c86e81c52381589628383e12a765894201573b83065ac2ac7c02d046e0ce4ac757398c6608dc375867eabab57540ee5737804e4a92b9ad3ef1f2d5cce2c3859eae630774b97c1ad2dc23b92b96c1ab2dd95cae228840cae5354848e15727889610a2b92c3db224520d68e088352116009c0df81c922463e5cb91c0fb01b95c862b685d923955c7e2ed91caae3b084caee8216ae3706acb8b8ee4ae333b948e5971782025c5624e80c8ae175c2c7725713830a5c4622b8572ae03112c2124835847237bc6f88835236e0dd41bc91ad048208ec8e796fb230920d641a8def1be208fc122824d235a46148e7837d2e015c3e0108019089a4df2b85c4792e0704040645701ad4255ea41ac2390232)))) (q (q (ReplayFast.packedGroup 6 0x3048e48443040a20d40878027020a1f7cba791c28fbf041442144e981c60354010801909d2022c0ba91230ac7039c07696de89d31f7c043802709d23b9407191cd2a0a3e5c07391230ba6077a274c0e301ca5c2206ac095239e03048e48443040a408c41a810f005e422c02480d509d2470c28396730ac6144428b91c5084a111c3efd6c3238d158e09c95110fa913a606a908b009202548e780c12392110c1029023006e20d42b184e922461f7cb7096ae8fbf110c41f856300921f843ef483f8ac6012401b8835021e11348e380f527e11f868e58443006e20d401796f72a8e11e42498ee5238e03b42dd955f2a7e4d5c41487c7106e210405e84d30aca0034328841c8fbf472c2218563009220d4087802f238a1114b79954709263b94ab691c68ac700bc2888517238a111421244e9804e5c643ef91c5088a03548458049012a473c06091c9088608148118037106a043c0178563236e0604b6a80e301f61ee4b398f970f8a13a22b1d1c5088a110c41a810f005e1e1c2b196f70fc2471c3ffc49323951f86024956c8ac704e441f85628fbf03548458049012a473c06091c9088608148118835021e009c01787ff2a761f843ef87d70272472cb8a8ee52abe471c22684932ded4abe403806c9087009cb75459d8b0e16723ffc443006e20d4087802f0106038c08080fb2a7e59cc7728f970f8e13a6b7b808f057f11e405e40d5a116012404a91cf018247242218205204600dc41a810f255e471428b82bf224603548e184e901c64fc206ac0c1239202548e78443204603548c286012c4913a604a91cf018247242218205204620d40179657238e5c3c2268181236e1e1c8e585df09265bdc274840b0ac61bd42ff87ff10855bae24b80c8acaf009cb2b8ee52e2a472ab2bc095239e03048e480490886081441a810f2adb5444aaf42bfa39e47242218027035a595c15f8ee5239611640419714a55f422c01392af0106111c22291c723865bfcb6180c12392408c2838049012a473c2218205006e20d401693570f721f643e1956d080b101419f85ff0c02085c8c256e181ea5b82b61c0f101d65b7a957d08b009202548e780c12392110c1029023004e008400c802d255e144415f91232d865ba63c194e4857f00dc41a8027005e069c0d6965721ba3b948e591c7057e551cb70c5bb0f7d5b0e845902323965b0c86e81ab03865b7ab61d08b024e4f4c9fe91c1039256f47cb52af805e1092060c0c1238a112495752cb8dea137a060d2cb22460304b57d55b238d595e0d68ee5239655e60829656aab7009cb7c8f972aa303fc06e55278c4a0892060c04d106a02548e78437040a408c01b92cb224603d49ab87d92a7e1f1c0179527010e01fc0bc8185211646dcaad91c32af255440605579835a55e2060d2cb224603d41029023021e00b40178137067e0d148c28213050a0304abccee52d86472aaadd023006e013404a91cf086e20d410280f50f721f0c01383e12dfe556c2005527a04600dc0268095239e10dc41a82052596448c07a87b90f864d5c3ec810f004e00b4a9396d5089e470c1f096ff080217fc300955b230a422c10b8121067e43740d38136aab7013441a8095239e10dc1029023006e03d49ab87d9021e00b42ff8601230a085c19f972f026d549e41a8095239e081481180372596448c07a953f0fd6020ca9385b92ab65cc4845555b8b724b2c891820520465c840ee5527aa4e422c0ac856eaa4f02548e7843720464b2c89180f5006e20d40879526a597008400c81832596422c8e685cf2ab6022c07d8f9703924702aadc18329a5556622481830a46173c2b752cb83064b2c8e284490a565c7c2b752cb8242437404a91cf2596471c0c18205204600dc41a8021003200bca8f91c3089e5c84b58808b1dca038c048953f0f8e02f4aa8c4790811547e026812121ba110401b88352a3e3b949c6c1ab012203c49c696f0aa3f060c08091cb0bb6077a965c4532e8d08168118169236e059cb9240d386ea46b204ad02300420254069816702d6448cb7591c881a70254010801901a6472422b96eb2246081404580f92df23e5a102c0212dd605e484596e12245034e04a8205204620d4087802f01a604e43ea87d90f82208c96584792e52470c21d9551080a0ffc8e285ff0026112c99e867d235a188c11152cba0460814b578095005e034cb158835021e038c08296b9238d034e28391c323961144b614095a0460814b578ee5012a034c96591c902d655e40878835005e5564aad951f2ce610d4b49c425238955e641a810f085e1154ba29672aab714447728095040a043c81180d3259647240b581390faa1f7caac96d502aa05448455559821e05ac09c87d92d5e20d401780e32d725a148e391c30c1e1a0426c840aa5975abc41a810f0042006401784572a0e470c965908b02be5564045857301c659cc21891c50a464732aacc15f106a060cb629123238a10c4aac52cb88ae5abc41a810f004200640bc808b01c64b2cb3984312bb24712965c12121ba024400c8457004205e4045806902ce05a489191b72e8e4b2c07d9713238e3e5c288852b238a0f84abc40d3a04637bc6f880d302be05ac0b4908b239246dcba6957a81a73b9406980e32a3f03947cb828f804e0372069cee5012a081408790232d5e034c8c28835005e59cc217828f08f2) (ReplayFast.packedGroup 6 0x13f40cd85968fcb1bd43d747e18e720e0a3eac3dd0e451f2608085d381364a922b2c7990f5d158e06180ab84ee02aa202cfcb249e12bc92343f98d9e4a9424f42bf8dce18fa0aac6e70e4505460af953482774b6cb4a874e827314cc0ad40d5a6ae21042b24095812a022404281550a221f840aa8511057e05448458119204600dc09090dd012a022441a802f027203543ff96f7238e11e48e595471dca03c4b9687c70f7a0134b494139886a04ec8e240d5857e054484581192046025441a810f01aa471402691cd07f204e4b3987db0ac620548918399236e0e4cab596ef068a473c12d918487f3054484581192046048486e8095034e448c8e585c928ad035604a8089005e03540aac15121160564017809501121014b49413b82a2422c04a8089005e04ec8e784432d8d04ee0178151211604940918155238e019415f81192046048486e8095010220d4087802704aa096c13091ad230a46dc1a296c523921ffc09d87d90f921fcca6e968f050a0fe4b96843b1dca470c296c497019510160a8908b012a0214044802f1bde37c42028435086210dc8e491c3239e541c2964405857e054484581192046048486e80950102009c20291ad049e09548e785d3034e06ac89191cb1dca5c6ca8091c3238e4ab4283951f2391174e8e68151211604648118037106a013415f8095080a46b4127918504a646dc09090dd2d561f649ab8081004e158c89187d52df6174c8e347d582a2422c08c9023106a0afc3ec87db102a1fcc3ea8829012a10148d68253236e093c8c2834504aa473c20f8419002654e2202c4051f2e009c04a808101b9101604a8081004e1014b7d91c7239a174cb7c91228ba702542e99456880b0544845804d057e04648118037106a1014009841910521edc07380eb2246471c04a80850102077c2ef91ca880b013415f81512116046481180370242437404a8081106a009c415841f083218941f091cf2386096c1309185236e1f949ab87bb0fb21fd4b55840503563b923f2c0950102009c07580e50fc920ae0a8908b0242437404b804d057e04648118037012a020441a810f004e20ac41487b30f6e0f8407580e523861f968e396eb1dc90afe0a8908b0232408c04a8085011205acb9f91c882a3054428880950112021415f87e1a39247342e6856e8cdf04a4a9b42bf82a2144404a8089005e145cb494221811e1f820a8c2212246054433791b682a30afc8e48165021e05443f28815057e47240b28095010a20d41c78393067e1e1c8e7825b230a0d140a490228fff0254044802f0a0e5bdc3ff91c28fc70b3ca9342bf8442448c15f85e528ba02523f0c0e5017919be951809504a646b412c918503c209848e78089106a00bc33787e50fee088cab28623084e4712337c10f02a2057c0e290230236437215fd1c7057e057c8118163236e0884891811b21ba071495145298d96186a15fc2bf2e7a408a274c29d0d590afeb618049057e1f8c01b883501824d5c8e18095011200bc2208433239e4714213866f2e5510161a294dd050a4a9215fc10f02a108860248835021e00bc0b081b721ba04a4093811b204600dcaad91c701ea05549f8420583c2087a060c03b08724d5a04ac0950236046486e908b018206dc89141f38892022a0aac42f088210cc8e791c51bde37c421c843f238607cc8e440c1812a05ec06081552da907cea8385290e9d055608d90dd0232422c07d81c31f2d0356288842481a7179c0ef40c18106025408c908b0236437401381c32e11025641a810f004e008400c9023006e02548e782050182472422180d502424374274815502ea034c8e381092e1e022c8e184470a0e4714026940d2ce611e40d596fc81a703540aa81750182472481182bf0a0e470c069804d008e47147cb844501f65b52069c0272046035409090dd02aa03048e482bf0a0e470c8e5971b09d202548e78443040a00dc41a802f0f721f14069808302025bdc77284792dd9034e811810f004e035409090dd02aa03048e482bf0a0e470c8e5971b040a02548e78443106a13a401b93570fb204dc19f87b90f8a1edc3e0817500420064016808b2e2a111477291c5012202ec1428213230a0d140f991b72382071c7cb80db0582088406942bf82aa13a406a812121ba02548e780c12392110c1029023006e20d40878027005a0afcb9081ab01063b948e597032a0a5c5423c8f972386011c9ab87b90fb21f0c202813a857f03540aa817509d202548e780c12392110c1029023106a043c0138021003259cc09c804d008e000c00487d9238a3e5c3e4882301f6022c22291c32de25c2c1ff415589d2035409090dd012a473c06091c9088608148118835021e448c0d38155238e16ec15f91c30a0e159cb39878700965c1a15fc12121ba069c2218835021e0afcb39804d238a47342999418857f16ec09090dd034e110c01b8835057e11148e287df809a4e2a15fd1cb024243740d38037106a00bcb7b954708f23b9404880bd0f8e54fcba54155a046035409090dd2246069c2748095239e03048e48443040a00dc41a810f005e1f7c77280910fc211340aa87b92ce61f1415f96f682ab008400c802f009a011c8e28f9701fe10940aa808a8fc313a404a91cf018247242218205204620d408791c30a0e21a4b3947dfa046035409090dd2246069c2748095239e)) (q (ReplayFast.packedGroup 6 0xae2c02c46f094d13ee0ac84fb02552d4e9688b52b00719b4a9e54938be2524ac00c64b18091e163ae85ef272a0ff439787850a114f3e3c193ceafff5af40665799aef213bcbcc94baaffb1a8c3a757fb8d96129abfccb0b046a32d2bfbc75d09da5e5abfac1950312292aac8d5910b8e17548a35591a292178490b423184625642bacd2cd06d90ec613d933107620cec19e97590d3e11d4239975700a600cabf9c15b07055fc622087bcafdf06ac76957ed87fa493abf5c13511bd5fa60b4850aafcf5e2458357e588ba1a3abf1c0d705ad5f86372868eafbf1e242819586afbb062487d57db834e142abecc05300aa1912bebc6ab057122d6be588b4ab731b4cadc57d5811208dabe9c77b0b5651b2be8c21d0c5d5f3e0f38236af9b1decad457cb8d9a1872be4d7c90bc217748b757c9a4a617a48bc57c7806e00ec28657c5906e208420057c38ca21dbc3c557c18d961872bbec3352ef95e5e2f89796823f047c0a341ef866e07babdfc27d04f200cabdec4bf249d5eee337819aaf73141c8b957b78d7a180abdac76f0c4d5ecea8f8722af5b17c4bd657b190a20d9abd7c4f70e9d5eb636e868ea5a31d5c968576f8eae5dbaa34c4ed28d15eae36b979eaf5308d41c043858f0208d41c2542faa7a50bc93057a7a49a11f478e52d18ee24b42bd2c0872f47021434057a18d62196c37e579f897e1bf2bcec3fd2b0d5e6e0d390e8af3306ac28657978eee1cbaa31c21d28c55e5610e838b07015e4e37687790c815e462a5850a8a0b1d5c282574dae9a0692bc7c041007a0ad2bc4c6f124bd554eaa997890c355e36015802f03355e2e1f49788a8d71dc4a35578988a21022959c6c725655e1e05c86c305255e1681f8f03035a451abc1c6c30d1d0f9e1f38476af034284bbfc1bd1f595be689e96f921310eee0be9524876709d419783bb07654d4e36b9352ab73194437f5323ab724c8c1d9577da6621a842a0577989de5de2bbdc135207d5de622f8580aeef5af406457758206033abb9c3e7081d5dc61048032a63b00ac98e576f8ee2152c3c6576da25a40ac0d390e2aed701542118032aed3094c11b5767820a174abb2d3ef05cd5d8e0bc815aaec308d4aba575f8a964152a57c781295d5d760418426aeb7194466a450189de16021f7c3ef0a014d569aa86ab0b295276a4e8b72aeb31d341d48596aeaf0ba49b482f0aeab0cecb859330a6574cac11b5753a4ee1a8492f57518ede1b4c3288628ae9f1adc149574d80561402ba5d32b0c3649ac3105749ab724c8c99855c78c42571c1095747866a4d9c27b819909fa21541178032ae8b1db43ba8c52accf026c066558b865e562c08d928b29fa0daaac5c32f2b16085404282592ccd50be130844b0d0109ce139942eae8708d4b878389070200bcb9fc17702b55cf611a87812a7a0e04323838b0f15564637782e92b221902b9dc27b25b95ce608c815a83df09e411781ee950b28cc5ef80b915095cd635c875b0c095cc623a8032ae5f08cc0f7572989fa11cc2c8572588be15fab90c18b26295c7e1308680a6331bbca9e82350c8e4c62b8dc6eb04e20c2436482e906e20adab8cc2710d921ab2b87d2612e0254f2acec4f72b395c2e014802d03395c2636c86e318f55c1e13382f5277d137626d84dca8a70c8ca2956ff8646564ab18c65b2c610536024814ca9631e5ca58540d88625032986c281261955ae0b4956aa79f1e5c9e743ed80aa0fb21c9c171072551063ae94408fc709043f1558fa652563aac1c0792b054a9e34992a685a31b641684851849e2142956c0512559471e1cb91c6ad5705a4b5556a981de5aa2a44c5f729115b2e12a9738ad6f03acb5b47ff88e61ffa246c48d2d955a1e07e9686aafb0914abe54058ede5012ab2c25b2ac954be12d952e8ac711c42b156c184b25b02a96c25b2a59537611d94dcab0f1ac4ac3566d835259b2aaac17d2aa9212e36e884aaa130394a8454db84ae536aa7bc0eb29ed53d607b94f4a9031acca4048498ee62122422c773108920ce01f8832ad670264b5956fd82f65492aebc4452bad5bee2279610a8971d9ca2552e3888a4b8a966c04125995be60de8fa4aa030ccca8056f7835a40c2b7ac21d07015236184948caddf1ea463456eb8eda1e6a108c32d072e0842b70c4570aed5b7e930823526b9068612e81a0ad8f095c10956c584be1a02294c4090a521032b61c43f01ee1edab57c105019d0e4e3c38392ad2701240b287bca8e3084ca388214ad130904300965783c20802b12c0fd01b65a249eb400d801a0362ad1c27d05ca4f5aad0c0532b4555b607f93eeaacb184c10b555b82e21ef2aa3c6c90e4554ee08185d2aa7303f4a045537820a1264a8d55358dea138aa93d4130ced547e34886a1056d544607f80da8a5b041429652a184be4a82a83c0a9014e1ab2a80c3310065511e429943b832e00ca9bec6bf08be1202956c17526f94a8e3cb943aa49f117424051cf8aaa1e343938508a38f0cb4ad042ef888e109a173c2ef0d420b9a573c6f10dda2b9a8e2c5f10da61a3a8e1c5950b2e13dc2da51c18de209ec1ee82eca35b3f2c28b8fc087f30fe4250484182ea21040ad84ff0b21422ea2384a69be30f541d648698bf617dc043840c908703ec9f7484182ea5a54a568596907f13dc2d68590906b1cfc1c1482b872e4b623ffc02b005e) (q (ReplayFast.packedGroup 6 0x2d341d586ad0d9614645f18c1b15124c2c6444b4d8a325dec5a64afd866a5d0c98d93110ae209941e78381043a146460d8a8919122bf436b8b5d85ea2d6e06b82d2961b1df43d48a9f1582275c2b68335161a161c42a961d043a3214c069751026a5d7c6444b39a4da572411b4b0d8efa1ea454f8ac113ae0cd49c193110ae24d9c13f83cf0702087411b807b190a4994ba8949495834c6c19a83b7072e20ac1c0962d2f612a7e3be87a926360cd42d6984d2efa5d4caa6819727f60edc1e783d3028e0e04527c21d15825d445ad8a4f161a2a7c09a82f520592b065288b5d18622c3c09a80d71e7522ce2ac8335116616bcba9954d15812ca6931812107320e0a560c77d0f520f3c1c08383043a052ca334a95810a0e64bf948b38ab21df43d4931b066a2b04594982311662a5461284ef30512a5637686d9217e2a5413382f501ae5504a3182d291672ca4c3188b3071660941c04b29994a42fc6184ac1866a1df49fe93670de20f3c1e9838325fe0564a6448b3b0c60e2c1c0821d167115665f887570ab222cc59489f7026a1ea45d88ac12f222e7a560c77d170e1b5c2d6954d175e1dbcba886512f860874313878907160e04209854525ad22ce2ac877d11662b043768519238a619c6624ac18efa156445987a913ae2b045e64c858eae2d6c64381352f212f363ab980d026a5e448e24ac18eae1df42ac88b30f52275c2b686f1301a3314191813504e20c1c1a5948b05d207c4a82821d05721b343678c85179a169426f854b2f4e51024ebca51143628dcad28a4f0dda1462459c55917e21df43ab84f70b5a6134ad5954d0f521a44350869f0da261540c388b307160e641ec83cf24c6066cc37809b2f860aecc3648b3830e1d5c4eb954d0efa4b3c1c0832130de0e94359826d04d62b0445888b3161a04d43b797510ca25f0c1a5823b043e55043c486fd071a1f04b6152cfaa9a1df4967833706f608dca2e853ca59f08740c3877d070605640cd986f0052026cba8823730da093c12882b893af278c4eb90e9864609ac1d245598efa2fc4a6f85592b0a2e7a2acc32d0efa1ea4c10839710560e04b1685590dda08d40c4851915fa25361e093ea8ab30cb43be8397070208742ac820f190a32f4968420f8ece083c1b645598efa20ac0a583970ada0cb419f87930eae5e24c05818929124b3c27596950b0616341e983d52f8e51ac0ae90e9220a4344871894d0ab2074caf1c2492bc560862b6832d0efa294450d8a37072e20acad2854b0702293c11a89d72b8f20e4c3454df865a1df43c984f70b5a6134ad594892a9a1ea41cb882b0d221a7c1c08159107e61542d2978d033600a404d82370112550ca6f4bf1b042167c3d48bf12b8e526c5218ca5184a2d540c486b30dae0c8c1d2986104ca4c62ae3d85d033e290c6528b3916aa0624c31821d026a0e2c1bf929f1fe9519ea338b3897e36084196877d072e0e0410e87a930ca087411a8bf08a331dc42a584ed0a32508c96851c5969a617c57e4cc58efa1ea43788cc5046a5d0ca9e92612e1e1ce419b83390896506401597570d32571ca17868106fe02140ad4cc5b05e15b43ab8cc50d6661c41ea980d06464714276854b0ee251ac3978e3d037e36b2c38c6b30ada60341919871238b306c5448c870dae09a43b78651238a1bf42568626b0e31d5c276854b0ee238943974cc596ba322466283232fed61be5ae985f161d61b654f8b0d30d70f0493e58698782035c7d8586784e20c1cbb05865b0ba2e9c6128b0504d60f0437297e2b04b087485f9751185d519ea339751304a321aa33ccc519121dbca3358638eae5f0c65190bf185d61865d38b0530be2d52b43c2512d0d617e1e08f0eb0bb526cc104bf384a20c7a16ac26907820bd416a4bf1a9362ce6652975119452cc659c8b30979b2f8c5f98bcd2b4a2fc2a86c3372a19616ea8282baa8f71aeca3d56718d5611cc23a967100652ce65ae84bf167161660669667013e165ac1fc985130200caaa9d7712aa50d461a8874eb05f60bc5d8580b87060e040a5821d3016321660d8c87307e3212c2bc54308924f0ac2ac4f70b5a1662c29c1a720796146b16853eb09f010401f836eb09b1bc4ad5c77b2b5551ee1c583fd0eae51ec9ca81f10f0e0d9c096850eae7305ccb9c584ba24a42340de8f98b0930a04988420f841e082411b432986520c9c3d887ed03fd611e0ca857caf330ff4bcc57bfa6d65efc2cb58458f024e62c21c24f046d60f6371983cb07f1dbc36e983eb0831e5437592b4b07f192c314583d8dc22b929a7c6eb269d60ee5d39497176960e604780e5017d5c663759718b06f113c2bb58358a7a14ec27c8426b0671e4c378934eb06306640cb9312b05f2e7c5c395a5175d60b63c986f12569561627687712b0960ae1d586acb05315f40c58a1ab04f19b4391580d969a2ce45ad84ed0a961dc4c0658258a961dc49a55823960a42fc5725821974e42fc5c355858a965612bdfc4fd09fe5efc3565585aede0e2cac2851ab03f3ecc85481bd22a1606e0a5981ab03b0874ba8581b87164b62c0cc4c30dae1c02bd1d6e108ae5e8ac0bc6ed0c7d60562278410aee3010c0208620aaa75dc4aa958138ef614e2c08c0fb25515e462769790b01f152c549580d882e1462c05c4ed28d5601e138948b2eae5414c035809aeae08bc992580783ce) (ReplayFast.packedGroup 6 0x66a5e6c31717995b9e22a96e6841f083c1c0582f88de6152c14c2a72a7506862278043009e03f40d0582782f64afac12ca932b3a2a6abaac02700fe0512b97c70b2d795b062a69416a4e70f14939534f8f2e4d3aad3d84d2e1d4ad63ca92b4ab0709fcbaa52b38f2a4aca1c9c24d072555c60389582a97f1b14ad34e3d877a38f29edc79527b51d863b094be960b1dcc58253958ec24e523b1c3372e5d1af635e876283d707acb604759809655c21a1c75906855a7601c969cb047020434053b3a76645e2c0bc779302d60862d493deb01b17e437387232d7a0c5cae8580b8cb65f32bf9c3fd2fbd19b6336861cafcb0c5c39195f705755d069a29740afc3192c9da57df897a493abeecc3b282e2ffabe6c6d709861bf2be3c65b14b95e9e3768641043a0b5abd0d14f037a3ec2bcbc81b0fba04da9a9c6b526a55e4636b84c32f415e0e29d844730690f961f2840aaef712ec391575f89961ad438057318daa1bf2b81c6e119455666acc82fcab4f1b9cc13558b897616f2ac4c6bf2fc94f7637193dcab0b1d54ad3555383aa16fa597c4cb165d1aee3aa86bb0c0953a62a685bca9bf09c4375830905d1213eb5e884ea9a3130c2de42a5af1a109a14bc297054a1ab2a45c6ff0dfa5b0c3c44559a79a4c7c2ac8032908b1944422548984ce0bd4bc3547583120e8a25cc0d7097151ae3b39552a8cf04b41b353db8bf24f6aa31c6e70efe19b431f54238042508a662c757198a4ff2a29d76b0c8951463ab9790876b1bc41da542380e2051296ac25d25a9507603f831ea7fb17bc39753f58302077a71ec3071c794f6e27b9474a74b00b40cd533388ba1bf4a1184b0a5bf13dc2cc933325bd08c613c8230a66711bc2d252cf8b5a55328e2d5052ada129a71ec2712b1135462d697cc998b1d5c32d97de994b09a4651c45d2f0532363ab93f4991319443134c878daa4c3a642c09b2e0531fe191834a986b1b54b754c318dce1e0428c4c2f89ee535a612d50703352fc61e2879c96b70bd437f4b558d560bb25a6d2cd06fd2c4e1968397070120fead5869f107d2bf6bca97c2953f1b94bf24a8988c65f8252ac18b0365275e398958e930b1a8415d49838dc65baa4bfc6c905711ed611783808e0b1d34a8684730b3115e6a19833515820edc1cb946128521cc43c095c9075e562c34c836b265658b41bf4559aed6101e20383f089e31d5c2ad838d0f1911ae18382b881635ca4b988590815f02bc23580b1078e0cd43b6875724fe2b94b9e936d185d02c6057846b066a1d5c3b6927f0f3a4cbc058446b815e1db4235927f170d11ae05783418eda0f143cf4325845e5d5a058c76d307a5cf461740af8ab21d5c0578bb514aa02c464684ed0a965dbc285838b025a04d45b0812f876e02d6560873128a102c62ac89d7015e2ed452a83350f062b045b08135016a0f3c4eb8559015e2ed419a8a5526362a8c3c18ac116c204d405a8757064a13dc360897f13061e542bc8383070258b40ac821d2ba60d041a581fd198617dc38285a508f211bc3658985030e0eac2c381b30d5a02c4146828b0da22a24393872b09e213cc097868f0f6a2c4c5ad846a951304d43ab850b283a524c2a283f3199214e431c861c930b11bc0ac931115120a0413f8407307d1c1682383d307aa40ac805828d29a10d063c18ac126360cd41c095d30706056452a8b61026a02d427b8981130a1e543ab872d0e52142ca0e83410a8a0fcc2d2846f1512061c0cc83ab0b0e06cc9898539015a49e43b486cb0c3a4b4c35684a504aa112c382867e9513056427b93110b320a0413f853307e260fa097c46f066a26044c2879526ce5cf40cc8cc926262d34ba88cc3199a1b2c9a740b5875e2bf42c3961d208102be2ac8a9f0ada323452a875709da152c2858133130625fcbb792d1049a142421e8135071e204c9ab880f16c204bc0c48a8903a60c9c0d880b5015e2a8c3d9821107ea330a54fc7570ab229544eb818917e22a8c54f8b610646514c09a83a507820d2c0d98265162607c4056830726660ae254fc5590eae275c52a818917e22a8c3c184f70f2a0e5c1de948910562d54661962d02ae169435c8a9f06ce1b3c0f897352536196c1f98ccd062e0f7ca2c81de97e31e0c27b879504d249f41d283c106421ca41918b132e7a2d84664839729120e04a74821d0c521b7461a4bcd8d920aea5cfc30705765414a454b55a3fe0f043d78b13161b0c5c364937504e2616a54fc69708b61aac23793db17ed2a263b8854b09da1d5cbcb872f25a2332471e8647078254f458949d793ae1564544859f153e13bca128b0c969b192c3b14b0d8ada1d5c646854b0ee239949098343076e2d8254fc56d0eae32a463f876d09da152c732921306860edc5aa4a8993ae15642cf8a8909de509454f4b058db618ba1a0c383070258b4ae98d51206a40641a0872e95fb0ebcb0e903e953f42fc61a4a898f061d5c6548a4315822d5409a8a890eda0cd41e38b052e7a4db46514a89a3fe4cbc8238ca3079e58b4ae64a4f84d24e924ebc59f0ab260ec0cf89d709de50944eb97f528f9275e6548a43078a5f72459c3c3298915662ac83350efa22cc98d87a9153e2b044eb97892efa5d4caa688552c3a4fec1e98a4e93af1df42ac88b315822a7c3d4931b066a1e4c4eb8b0d0bf21bb457e85870b1e1634b0e92ab0ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x32ac601935b078a2b746138ca49957076c3b387390e62166cace8c9926b65d0c6554bef8d622fba655cb012b3a169c9cd8add2ee60ff491f4ca5974656745c04c6ba5022eee36a81db26da1e6c3ba8c3f184256745e793950c8e54f49ad8aea959f024c9b6935b159d15962b28092959f337452c8b228c57024c31584ef308e024c9418579171918ae9418c1681871b543d040938c56030c04987ab1865024e31581db0126030c3b387390e62305c6218acf171a51841db9433285226545758a7d0d321a840c386d905ea1e9caa086470c9251f461f8c2b302e161caeb9346959f305c567949b18552b3e0ed8c171776288c0ea942b184216b4c2695ab2a9a1b445674bbb8312288a5cbc7390e6a1ccc398839716260f7c1b382972f6118ae5dd8c79194a18ac5dd8bc30126030c39b982128c2332c5328b2303aa035c63c80c301261cdcc108ccb0e6250ac2df8c9d0a8a16b4c17853d030e2e5a5ddc62b0126030c39b857917362eecc108bb309864bec4fe4bbba17e2eaa32ed461173518ae061862b177618ac0618c6b0cba0f043159415217e024c061873714a66084524465d8c56076c04980c30e6e31ac85f865d0f56329cc268a591916331c324884a8cbb2c44c108b088c57030c3b387390e6218ac63c93e318ba197457c984d2e86314c63a8bbf1095197636b81db0ece1cc406b83c104d6197432397a7177d197635c97cc8c57076c35c80c30e6218ac32e86d727c6130cbe685bd0c8e19242a28cab01ae0f0413584b72f4e104c6598d51193132ae6558cd3163e4b3c5804cd38e721cc4c269743193132ae584953d1965197631580c3193a1974591984d194b42fc65b465d87825054532462ba51250ac26181d514c9024e061862b17be305c22e8c79097e1b5c0498af901ae12d2049cc7903b60b04a308b9b18d6117425f86d70d7217bcac48ca5090a4d4cbe6809325f61974acd4c6b8f56319a315c0c303b631ac31586b90f562fd46198bef87fa5ef2315cc6b0c56076c35c80c317de32ac35c8bcf09865f34944864917d24b3c6014cab83b60ff426587612fe6122424081f1015a1a2438082f3051a29f4636c3bd05692fbe35c8bef2fe630aa635c1db0d72030c3d58ccb180e076cbf98c4297771eac665462ba8fe499c50841ef89864bea061c0c319562f1a061cce301862c9c1e0941514d1030e3a881db18fa1ac452c8ce10c924e5460586d3138226f439b87310c065cd41f981f110562c4c0f7821d262e18ac3948777082632840ac931f07e200cc13e8bbb04d22adc1de80c32b892eee1d2818914d12e562f78a88959f1ae45758c3f27d609ac32483a50dfe1ca41639316916f062493e41db8e72076c3b388b719b61cc41cb8381043a1ea466b8c6f159e32b45608bbb18721b5c5ca946d16320f0413597e2972b16a42d68cc119262bd62619288959f076c3b38c6f217e30e245bc1db0ece1cc45608bbb078a4cbc6698a591632076c3b3873115824ea45dd41db83b61d9c45b8cab172922de56781db0ece22da567c1db0ece2b3c4a68af4962f1dbc3a887390e6218a4bca878a959f076c3b38acf18e21cc452c8b130f5231ac10e975118d92b3e3b381db14b231ac516c6db2dd5262637592b2916f062451641db8ea226243b68acf015e15543c693b5176e5e5c3b3833f03b622dc12685550b7a110461b4acf83b626243b39797162e076c3b3979730c615e45675863878a2622bcbc98313112c5eaf387ad162d32ae3988ac0984f49b41ac97a883b7076c52cc3972f51262652c80af0f56262252cc76703b62624bcb98630dda1cc461385ad14b2146460e4c278aaa309c3d494d1195529663b389890aaa16fc2de81d509861ea452c586588de1662c31c9892a9a076ac30c4a50b495e5e2778555067e1d44a61850b2f2e069ca3e579789de51f4933857b08ce16f4284850b0872044c0b3979708015ea639c87312f5126263b3873113122b045de49898ece29740ed8731073a26245899475046a09ac58d498993122ef2c2ed4af2bb2498228dc7710a96146ac2dc7130d5926261e08b13046a2c6a459c26b0786235a0edc98903b61d9c2bc88b30af226240ed876726da2ef4135985a8a3713b428d585b8782616a5dbc0370076143a459ccd5176e1db4459585ba8ea29724c4c989307f1eac0574c378b7e16f40b680f52d352ee6a1486a10f4d26561db83ae83b7076c05787ab132a076c05787670e623354589821d0f5a5d4466c4b158d8e4d3a4ccc59b25092656a52899513320d04a3089f8933326540ed80af28c21d9c3988b13043a5d441e287ad177126563b3936d1629076e3b3898903b62c549b68b1a83b726242aa8767067e1d4461b876f26da26644ca93b50f1a195c32c85bf02da0e3c4098a5d03b64d5a668c6eb061e1c8a61bc76719aa51841a08bb6931315543b389890f5233442de84c3186d60f6293856cb0371dbc328878893131d9c3d487510e721cc41cb8381043a5d444c4898d0ede155419f85bf0b7a4ed43c6816d01ea195c32c969aac630edc98d97b08a371d44398851b30361e32b17c6d70db22bb25e0cc6d18f2192c6394bbfac6258ba5d7d6f52ea10a2e1458486972f052c0e549f997122ebc4fc8b89175e2e5ca618bbe97132f045c4583b81424fb25e0c7ab178249fc3b68bbe93f307544fc58358142) (ReplayFast.packedGroup 6 0x1b9c1de83172a8e111c60c97e504ca09c454f8afa8903074447f809303b61ae4057875107fa473ca3d97f304161d9c39886e70c8e18fcaeb81b50e6e0f4c24085a5247615b429185911859074e35584a083a307440ed80930cb606d40e98c7b074f121c65c41d383a2076c049864b036a074c65a8c77217e31020e9c6c703a607440ed80930cc2192c32f8647036a0cfc39a87330e621b9c9cc83a712da317c4b48ca904165fe4a9e8397185a16cc06b8c3723ea3e94b6792a8874f1cc432386e70c7e104c9cc81b501261d4439c84b9041613bc28590bf025a54f41cb8aed2c620e9c5c744b9aa7a2bec25c8c1883a71eb40e9809303b6196c0da8b89156a024c0da81db0cb6191ca9e8b2526362f14135850e971306d404981db0cb6191c0e9953d164a099c287c1b50126076c32d86472a7a2c940e88cb90d722e546224487a17e31121d9c3b3297a2a1c0a78afa83a7076c049864b036a196c24341d18126076c325865b036a07440e984878f5a337a0e9c1d303b6024c32581b503a233240ea8a6283a7024c0ed81b50c96074463b81d309e633220e9c09303b6196c0da864b03a2337c3638c7708de1d44ace84d70b36326c250854b09da0fcc28441d183b6024c32d8647036a1cdc39884870c7e1bbc3738c45164a31ec0e881d30f5e4f7cace859b27f6327c06b854b1efa173c7e441d393322e220e8c09303b6196c0da87310c8e121c31f86e70e6e07444cc81d283a3024c0ed865b036a1cc432384870c7e1b9c0e881d38a1e299a0e8c1b50126076c32d87310c8e121c31f86e7136e26cc63d86ef164a3114348846f08f2198432f873727be56742cd91c5193e035c2a58a670b7207440e98fc90f7a172c41b84d31f892e2666684f3841616fa243c09303b6196c0da848718f6104c53384f3199a082c2df850f812606d40ed865b03aa3332279d59d193e1dc4a0544878ece575c23786470e661b1c24381b50976135c2798c6925f628d2279c093015e082c2de4487b01a1292208c5b908ba076c1fe84790d72024c19f87512f3a2e249ca8761191a121cbf6864703e203c42088bed0a8a17642f385090a1e4ee427981ad02ce57525f6c45d036a4b3c2d381db07fa121c0568bcb26be2fb2967c7ad193d2fb60da87370e621eb464f8ab50a7a0ef415a962d07b20d9a208c1b50ece1cdcaeb9773081e10449db873106ca327c15f8c9a97ab42fc6414bcb8f5a299a5cbd62d105523fe0da88e10af22e0c52c8adf04d60f04a3a8a1291c3024c470983f11c21eac5eb48e18af223845bc88ff17aa06545cb48ff91c2024c0ed92cf17a61dc42a695850f522f72470c751012615540ed8bb70dda15e419f87310a3216fc2de81d503b2075c5e594410cbe196c33088e1286e42fc3d48bec91c323fca4d88e0a88315545db86b9276a180cb9a87910e4e0fec122850b186e0014ab54bcbaa9a16b45e584c30f522f9a9f5c65b268f1b64669c2f52a812e5e2bf846317912e262a583fd28812b3e325878895831e841c749958cb65e7a459c7ad14611fce14a80ef05211e8633082452e6919a619585c101e603b4149432b81ee03c414942738bc6179c8b7420b8aaa02ba00ac32b002906d6049820b036a09cc05787310cd24db45608b888cd31cc452c8ac10126082c303c76d0f361b843718ac886cb1cdc398958c86bb046c0cd42738af206d41058b9301261db43cd86e3012615e43b6820b15961e6c36d8a591711082e1a08092836b15e4049876d26da1e7c9ad927f078a27e404981b514b22b2a0dac9f9276a191ca9e8ac88127024c0da81f5878a181a0dac579036907363ba8a3e836b2b3c049c7f303b61ae43d08093039a2adc3a88a69041607d41f9929b03e20e5c0da420b8fe6076c35c87a118fa311cbf98c0b039a2adc85f8cbb077a024c364831704e61cd4c2086e72a3e0d74105823703f31ce4398838083eb1fcc0ed86b90f4231f462397f31816073455b90bf197629a4049873508de1b249598397036a0a7425284bb0b82024c3f987a118fa073455b81db0d72311cbf98c0b217e32ec1de8a69072e06d41b2846f039e2e5a0dac3bd10760d9c056812d03aa06d20e6c7f318fa073465d90bf188d07360e680930fe622cc60587a118fa11bc53481d5289e0fcc60586c7094a02b40da85070b7d073639881cd1582061c3f980931166302c36387350e661cc45e3927d078220ac59381210dd630920e6c7f30ea231f43d081db0d72180c94d81f903ea024c4df89bb0dea1ce45348c4703aa4bec2df84c1098a155c03687bb103e1fdc33486dd132a2f1c1348189039a0e94bd6821f0e5212b431748b38fe631f40ed87a10d725fcc62347a18fe622cc3d08cce91671e8461987a111662c4452c8caba6da331a459c7a10dc215e44598bb285171a341454ca58206546a1d1c3c507451e863d680928c0f1e843cf868b0c0d120622d86970d720ff49ca84810c8e5dea635c26b15111fce3d480928cbb13bc1fe850c8acb1fcc40940938e6215940498ac11735024e32e80930aca31e436a8a33177706243ce8729074119762b28093078a0f1c32e8af88c5716e43d7449b877a126a2b2c62b0ac92b3e9b689f926b62964569462b81262b3c36a87a1177618ac049936d19664d6c1e28b09184e2eaa5ddc093159e1b540ed8bbb18d62fbc3cd87730f42)) (q (ReplayFast.packedGroup 6 0xca216bc1b5002a078c5f081db0d72045c3a8860307e631ec1438afb03ca5c2454386fd0d9e12ec20887ae850f00540da80930e622964589981d18ed0796b848b5a83c7078c3d681b5002a31a40f284bd183107960ed81b5002a31a435c81e5252a30620f2c11703c611e40f285a5050e1c743909254850f476438d91e283cb02b4049811703b606d400a86bb03e20bcc1468c6d150d078e0ed81b5002a1ae40498c7b1832064e36b899483231dbc36f862681831b24a46401583b61ae41ac8117036a024c19f87512e6a180c968803907f6143c00a89b70322333410587910f4230da00ac09303ca1c9c00a850f022e4b441ac80c103261eba060c093022e076c35c83f52f9a02bc37f86fd01ee5cd412181e50e4e005428787510c060fec1f9803925a206d42f7833f0ab6197406087b70f76204c3e087f503c61a3c23182d71582024c08b8359036a1d9c3a887390f22141c14342d783b61ae408b86fd097606d4ace841119360b5c367982485af06d404981db27d60e9a143c2d70901078e121828703c607fa16bc6ff04860cfc3448b0b01ae0bd40ff94dd0af2078c5d683c105ad1a26160942f070a08d4112962d203519764b0959d12dd0fd604981e50e4e045c0ed833f0ea2156c32e86b90dfe1bf407b97350486180c1fd8039272a1ef441b84cd0aaa0fd43c8455b8ab65fa43c8465d836a24ba1fac6b90dfe1bf407b973504862e2430141e58a1e076c35c81170ea2180c1fa83fb2e6a00e40499395036a17bc19f87890f164ed42ad85030f424ff40f286890cba550437e80f7172a1e143c4855b04164b4452a88ff2b3a25825cac6b90dfa1e840028b898182204c5604a558f12156c47f896fa17e25b247fc6fd01ee00e4a4587bb0f621fd423281ff050e1a3a3c2c4cd125e4dda344c0930ea2045c3c4820b0a1e4b441ac81908cbb0d640ed86b9022e1d44301801501261e24281820b0a1e4b440c881938db206d40c98c9b074f29645814193ab3a1b5c34481b52c5e30b42408c270b0206545c74191836a327cace83a6802b143c0ed86b9022e1d4430183f52e6a00e404992d106b206d419f876f0af61e24057850327fa079432e86890da626dc64f959d197216040c981950322005232ec093022e2c5a287c1db0d72045c3a8860307f65cd49ca8359036a024c19f8c0911fe30143b786d3262e50143c486ff0dfa08ec2ad80f72d390d6608b81db272a076c1ac81b5012623fc602857b0a1e02ba2bdc76f2fc1143e04981b506b223fc602876f0a1e045c3a892d117d61e242a283650826189c36e8bd08767020406d428383d20a0a1b0c18907490d66049850f0af60fcc1b0820b015e076c1fd803b06b21aac3638117036a0cfc3a883b3276a1e4439387a10a1605a4ac584a5013a541414f83d5254a038cb678ac110264d5c023888503aa3dea2bdc11703b61d441b1450f822e076c3a886b90c0606d428781170126076c3a883fb067e1eb4057820b0f221e844b68969186d143e0da84ef25de51fc51244d78ede56b21acc75103b6024c08b83590f5a0ece10580af2e6a4ed43c881f10e4e0e2ca33850a86c71ae430143618d8e135c20843598e6a1ccc3638117036a024c0ed87510e6e1cc435c860325a20fcc1d984d708221e141b083590d5a129436886e7015a12043b786270f12104c2a2850706c6320c2e3853886c742fc52a8a2486c325ac85f892c86b30ecc3a881db012606d408b86c70d72180c1f984d708224b441b1836106b21ce42bd8c2d12de320c2878cb50dba2c5a2bdc75103b6024c08b86c70d72180c1f983b309ae104432e87890a06116c2bd47858ea2076c08b86c70d72180c1f983b309ae10442dc86f524de12840ed86b9022e1d4430183f3093e54141b184790126197435c860307f65cd401c87890f16156c28387a120a23ce402380eb26f1197634f8093022e4b441b1836106b206d439c87310e4e1dbc24097d90cba116c6118c2d0ec6160498f818709f51976398869f2fb21ce45ea850f8ec64c7c27d81212b9a067a240cc41217e32d2208c46f0b3612821d9c1db0d72045c3a8860307f65cd401c8735036a024c19f80af04164ed43c8876f0f420ecc95986e7135230da1d9c11701261d440ed820b0f2202bc9da87270a1605a43b786b90c060fec0da83b30e661b1c39a86e70d5a11c40ed8093022e1d443c887a10d72180c1f9973500720cfc2cf84110e36127ca8283bd071e4a9440a80e32d9e1eec0238fc888231b9c1ac81170e721cc431f925b2bb20e0a1d9cc4125de32d20e8c6d3162d045e04981db0cb606d408b81d1181231ec9338cb90d723114bf98411015d045e0da875103b6024c24081d1022e23fcb92875103b6024c0da848103a2045c47f92670bde1ae422f850f0e72061c1d98b9d031a28d2287c1db03a21d4404981b50902045c47f92671831045e330864b0cbe0cfc60289a9134a31dc1fe84ef0d725de4bcc878526fa52ec32e8509022e03c40b593d4890307440ed86b90126192c0da8481180a31dc3d68cc92fe6310225cc3c1282912063d687310c8e074447f939903b61ae40da8767090231a460c84bd2fbe180425c86c90e2a4b342d291a48973074447f81b50ece1cc437386470c7e575c9cc81db0d7217bc2d28a3509722a1c96680b90a1e3c4c3008edc8a1f1cd439997fe8973) (q (ReplayFast.packedGroup 6 0x12de3d5814c88cf301c2dc84bd244616749104465a8862dc2230d039228206b477e43a783723ed21a6d33b18850cae12b831e8653111c21442d78eea1e720a6ca53069a2ecc16b8aa1029a2c440c4986a829b11a4378925f0652329c234984d19160d345d98a5303120b5c55086c112f61e8c619832b198e0534633432b8652329c234984d05ae2a841a68bb304d2294c1b083212e850c9e3bb846685af11a41948ca706562fd419382d716210cae234834d17660ca4653832b0dda1bc46638b1104d6319c3be81db16be0c8c1d297f7030e60bc645432b8d9e11a41948ca7064e2c44c168271060e17dc1da83a72a0a2e7c15c83bd06e10c9e529834d09722eca0a6c269082e1b743bb85f10eba13b4979851d0a9249f40e4868f0e5e12dc42592f708ca1184193832b04820532341c7952ffa166224dd36b0f2a164c2cb847308ea16d4a86849a8cbf08cca7841e389fa13fc34b81e289130bd49a9448389121a0c241465d8bf217dc33e457d8f2a213a234c7e51996333c1a68bb308d20f0c5888cab30ce600c3c0953d046a2a84660864716261af45af446988d2333a1fac271074d0d361a683f50ae1156e12d821488230cec13f933087eb4c6c5508a53069a0fd42ad8b1107a60f542088ccb0f5215f4667441184ce0bd4ba7841121bd15f61fa84688ab70d349b3451bad7a031a208c1a922490d361948ca714a60d342088b5f07ea319cb0e8135208e161c8244411866a00541cb83b706d10d362bc81f114a62d7c208838b18ce1d7c09a834c88234c6cae983350822333c1fa83810ed61e049968cc68a1f08541b444118f520fd4665850f162230cc9fd841101ae0eac7d3450f999609ec2088c32899f3e9c8a081bd21350ca61948a5289371df43a744818b3e47fa234d33b1865119e36e92f687eb4c6c55083f5199e0f1c588827b18661b84233830f2ec24d8466344678d82332c3cd87732632331a1facc330f520fd46658411a6362a8419a927714a61b5c1948ca7082208742338b11309a08d464594c1198d119e36b826716b910463be83fb879e0e021fad31b1542099413d943516221b9406b83350efa1ea466582f505a608741c083cf07b23e5a1a5c765026a0d2a1d3c6f111b50ca60c5832886b3026c0194329a8fa319a17bc7952f5d0b86174830d02ae0e6c1bf42d7b09a322c3d48ccb1866117436b84bf0962104c20b9261198d083e00a8041007e0db20f1c47508de51aa0dac0150369076e1968015072e20ac58996652c5a0ef41079758836b497c34d9594822f3dec0e4907e81270754a1540158126005428d81168323075450c40158126045c00a81b5015d005600a87a903c616e40c882e10ada024c08b855503b60cfc3a887390e621ae416b8bb7072e2c4c41585bf2e720754b1894410cb619844aa8aff174230dc1e091ec83c7064417081170126076c0f18a590af6024c0ed8c972f22307a170c0150126045c2aa81db067e1d4439882e12a9a16fc0ea94410c8e605c299882a85c3076c04981170af61ae400a85550e620bdc170925f0d3e1ba45dc89f9065261540c3894d15ce602c58e43299852602c65842e18b5a16f461484c305c10bdec268c2930160b863d48cb085af0fec32f86028323045c85f81170126076c19f87510aaa13bc28483fb0a16499ca61816727ce51f407a97db022604dc3ec8831099e196ca204117822e06442bc81e317324bc42318c14822f064400a8117050f1ea462d4117802a1ea416b8191002a024c0ed8767022e3144ad585ad309a1bb457b867718e60f0491541178e62064439c83970706305416b8093050e06d40ed87510a2215342b6811718e62964ae38af685af06442bc80150f522e62143c015036a06443d48c6483c71ea400a419183c606440f2d2f10d1a0a1a0c8c1e50322024c0ed865b0d7200543a897cd26ca303cc268c0c83cb064404981db0cb606d42bc80150ea21ce45c981e5150609a41438c5714560d84c26872918965cf4608884b18c50a1e0ca94850e5a15f20f2c1db0126196cb9a81f103ca06d400a81910de21cd4399948718221b5caa082f3093507960da8bd70126076c35c81931821064604981b503b615e40f282871822076c0498579036a07941438b850ea2076c0498579036a0794143865b0d72005417b958726ca0b5c37e84cb15b223845ed82e103210bde17b81db012615e40da81e5050e196c35c85ef0d9e167cac383f305ae1bf425d84a108b61a3c1358ae085ef076c0498579036a07941438ae127d629e216bc6d915c10a1e32d86b92f9a1ae42f78c57172631ac57941e58126076c32d81b50d7217bc19f81e303ca1b5cac397352f9a1bfc01d893715e60bd417b826b0d1e28ac230846506520d820f2c09303b6196c0da86b903ca304457084cb0db21bf20f2c1b51822024c0ed865b002a1d440f285ad26ca30320f2c09303b6196c00a87512b0e4d94170954d15c2064460941e38126076c32d81b50d7215e45c997cd170906d63d58014822f1dc45674015802a06d408b8afb0af22e7425c8a34822f00540da81db0d72045c3a8809303c6079430187310f5a29646348b1318ee4d9410e876f162e18b436e82e083cb00540da8c7b146a076c35c8949128a045c2f7833f2e6a0b5c62f8579050e2e7457d818d04d60794b84868f074a1bfc233846905ee) (ReplayFast.packedGroup 6 0x4c43d68760928b17dc09887ad0b7a330a3b0c5f719862974a2b81d51b5d19862f6864d026111a62f6813108d2193639e874b0b870c6c187855fa6520e02234c5f90bda191c098869b0bee1a4c39184bb0f5a157c2a2864d0c96170c234464d8bee17e466485c38b8607544a2455f8262191c349869b0e4617dc2fd855f089a102c2498497197e17e467089bb137e193c3268e111a0e399c6ff817101de4ba22afc1310c8e1a4c34d87ad0e4612ec2fb85f90bf61d8423c84d5084e157c4a292fb08d1157e25d85f90c96269466486610b7a17043c3855f0aaa37ac7048e0b01e650323b0c1310c8e1a4c34d8723097617e44a486a50d2617e45e883fd0ec2120c7048df51c9207c4056828d0f0e0ae455b4949b002302a2f6c3d90bda1a4c35285f70bf217f41cc8397079e085c4a482b7273e2adc3258ab08bdb17e42fb8cd519b61dbc1c586a50bda0e5c1e7894924ee2ef4191850518e12f4663b864b18f92f0eb138d96973f59646d143138d4a1a4c15c830906264ca25cac08502912dc634185a296bb0d14ab54acf868a3742098cb5d026217dc2fc8677159e1ebc7368acf0bb239ca5aec5f70bf22dc45ca8bc316ba2dc409885f70bf217f42fd972b2c22021c0448149042e581c5b78b9f16e92f0e5ae874b0bee17f439a8bc32c5a58441b6836b01122ece1de821496bb2dc43a5873516ba0e5c5d993912c5a2f0e1cb9608976f1b4c36b8c4097672d741cb81310bee17e466a8cdb173f1cf43a58bae972b19dc5af4b5d96e22d7439e874b0bee57d45c4c37107012dc6567813096bb17dc2fc867716ba2d7e1e78e3496bb393c5ae873d0e962d2cb03929f07052d7639e874b0a0e355c94f960307052d6e7288e4508fa34021a3c323068d2c8e69e85071be92c76b1b8e72962309549944ae18da65502567c5f9159e196c3248ce0959f17dc2fc975b19b52ace39e874b05ba0e02550c5f70bfa0a8412b8214951358e47394a799b7659e46cd4a65a59a540a4dccdd30c02392a4d8c6a30bee1a4c2fd844d03f7129c207413183f604c42fb8cd90bf2337c0da878f8c9638d20fdc5f70bf219da098c5f90bee19dc2fb8cd9136626dc2fc8cdf0e9626e41c5839713620f2c0da95f516e61dbc3aa864b1bae07ec70081fd01e62ad4a1e8bc514ce0c8c35c834902624e9c301843b0f1d294e6e58e590c0239124dcca530bee33644dc89b50bf2337c39e874b036a192c6dd83831c8607040dd8d311b2a2966090968094a70f545294a5581f60bb2529c1b50bee33642fc8cdf0c9619dc71a49b18bee33642fc8cdf0d4a1a4c1cb8677036a57d45b9864b1bae36ec0fe83cd07ae0adc55a49af9a62390c1658e00935b0d148cc49abad9e265622984e692f723840a6496fafd6220a4b0d49d18f5255622a865c929b29a45ba813518f925265ba8b690c962dba4a2ca6914ba192c531492f802a613ca3c492994c629a43288a6691ff1bac97f48e1815e31a246dc45309ba15da427d113225a0a347694841815e053241bc0310466109a418c07900ee00fc020807d1106237c4cd927b128d1fd605789348f43082c3c64785aa1a4a1a3b3c6bf0ca21bf23b2d2531f9a12bc92447518ea6606a399c4f72b691ca603880750aed15be03a80710add1c9e37096ea8dff1bb43bc97d88d1345f431291668a930104b6d451d80a201542a144c5925224940194467a636599a0f9c05503e50d36081810b2ab906d6532851d03aa0d34233978908ce06d45e18c430dfe32dc4d689b12e92065c59193fb01ae57040da8bc314ca31e479d81350af22dc2233c6ff196e119c603846f036a2f0ca4a84c5069a16b4621854916464fec06b8f7d10820cd43be8383079a3eaa2a4c6ff196e0d340da8bc3135a26c4a4a84c50332065c9898467180e11bc378946104f660ccc16975716e21b2c55992cd19ae07f495e8843238113164d686ff196e26c40da8bc308ce301cad7928488cf119c55981b517861bfc65b851d136226b42629749030e299405c81b183aa06c2262ca650a3a06d45e1949503aa119c5598a650172147423c85b91886137c25e8f19299e45b2260d8490199119e34481b5869a15240da4465b0aa1a7cad541b58dfe32dc2338b23098206d42c393fb18860f0406b8fb2836b310c0da8c9d2a9a33743bb8726836b1bfc65b84f708ce2c8c13581b508c91306394846716461bfc65b851d0b7216b462183c101ae3d7c9f480df21ee03ec94b90c70b7643e2233c6ff196e147423387290b5a327462184c1251231e2260cc9d0a3a16e44d789ab098213142b694b321de0f4c1ea83cf21c2433c87381d727b11cb612493868e531bfc65b851d0b72310c396846f0e511cb637f8cb70a3a16e4c2a8c9d0ada52cc8834729980e137c25e910288cf5e243d186ff196e16b42338ab304d2327462183a506422154ba1821d064e3372233c6ff196e163c2c38271076a119c36791c48e4f105c28e8c7929664bca37fca6503161bfa20dd2ef0e562a22006c06d0f7a201c3e8800d0835147628e814c8dff57b462146bb84ba0c7a344d31b178515260c48a648a3b1eac1a6cce3069a0f1c1e28b23178609ec93683d32ec24db466e44678142037407f80fb00fe4fec6218187180e117423387ab029a12f428e984d0afe32da28ed7890b5e52b42c390b5037e45b2233c0ff08ce)))) (q (q (ReplayFast.packedGroup 6 0x8646ef8e4f050a0c02559c7db1c8e31b45fa87d90852014412e8e0902d200dc2fb85fd156637d46558dc9008229646c28113026e0cfc1b896170432386c6ef8e4f050a0ab464d8cff0f8a3302655cbf50fb22acc6fa87db1c8e31b4214805104ba38240b48037068a5aac09b8d85000a003c52c87b9007a1fbc67f828d03fd2ace12e8e09025a32346e496ab1b0a2acca9c4ca987ba369a5fac7db19522fd2653c25105ba4ca25fac0370fb6391c214825d1c1205a49ab804b1bbe001412e8e090bee2fd41b88dc9068a216a214c42f087e10cc2148e4897eb0cfcab547db97ea3614089825d1c121f6c19f8cab2ad51f6e5fa8d85022609747048169194e04dc3ed881519560e3a660c09101de02ea653cbf51b0a09747048cab02d204b401b85f70bf217f42fd83451b92386c64682172c2e08641568df50112393c1428cff01de59ac65387c697eb2fd46d38cb787aa386a655c5f70bf208e412682491c9e37d438f84550cf5329ea9f8ca6966b05a459a43198bee17f42ad83bd2c2d097612e831907b6369c5face37038255b469047e3b052386a18ccbf51b4e0c643e28d850fc633fc0d58cab07ae37d2655c0ef196e59aa5facd850fc633fc18c87c52cda32dc5fa8e1a8fc733043f14bf5879637d23f1cda71b0a54140dc8d2084bb00dc7238bf504ba377c6548cab1bea0f6c6d381671c6e08f402582c70fc64fda660c3cd1c3532de2fb85fd050a0a34a7e8dc899570f2c70d4ca99c8e31b607b80eb01e237d46908cff18da386a5fac42f17e9097671b83751ace094c994869b0d4a097465443198d361a9418c825306ea09749948d671c6e32a617681bf038a369c4218d84994f109c7224bf58bee17e4b5f939c8fc717dc2fc86f50df619dc72743199bbe32747268e370ff217dc2fc831900ce059c0b58da71c925564b4f8e45004e1f8c72784572d7d1f8e3f186251a42089407d9560863338dc3fc803706322fd465381e11b9257d41aa8e1a994f55fc10f8d210582037a5fac23d048237d46388e4e863305dc02885f70bf2020c5fa823b047a09046e48df51c9e0c64a034bf581c6020c02585f70bf21ee45fa96bf1c9d327639e874b0711097612e932906ea0b7471b8d670392348264dc04b04821ee264ac64b1c9d2fd62178bf5086e10a62148e44991b1d2c39a8aa106d653fa645c80d071d31e608893d498e317dc2fc967698db02640634c6781ce03cc68b4aad8daa1b6c5564c458c9619240da4c33986606dc0dc8d0e988717dc2fc87ad0ced310671d8da498771a8c34995c3094a5b4c0634c37841e237a619cd5b0386344a614c03f0bfa17ec050811b0065309e0d68cf097ff2ffc6d44c139826110c2208e5c982753bc7364c078bee17ecb074bff9b3218946dd475b8d721d6c94d4bf5887a110c7244bed8bf217ec2134bc3ac2634da5b0c3572c052d7e5e18dba96472c8c6fe495588ae0c4a330c66108d306b40d48d348627097c32e4131862611a413081310bee17e41cb867d12aa115cafa83cf1b8a2da42fb87ad07b6368cb2c8cc316c207f45514469862611a45af4bd1abea0ada5b4c6a50d264bd25a5ccfb1c3611f47114ac199de366c1468d96934b08541aa82ba91ff356468881bd1aed1d8612a82368cc3412c69b460388ae19722e1c08301021972189c31308d204c439e874b0bee17e41c1838102ea1eb41ea8e3504aa534c33e43138cc211a4098873d0d4a1d2c2fc85fd0b860c4c142864d0c060cfc1df931107060e0494f96070e3609543b0823701064fbc47f46038cc21d2c39a86032cc60db236ecdff1ba60a34683462d9bd637041468cf68c5309141248dbe8c070c4c14285c326fe11a4098873d0d361a943a588df077e4c441c1838102424c4c050860305da2b1c9948255135d180e2fc85fd17a10c4e3308469062626942fc8ab10bee2aac098873d0e960e0410e875b0d721eb455b8aa30ede1e243c586030c5a18a49b2855d02e22b041f086dd101a20a420c49a5826217dc2fc8735238e2da45b787ad16ea2d842bd8b4a86271984234833f17da0c4c4d24bed867e4dfc098873d0d4a1d2c2fc85fd26224c6c1c183810242228494f93132c0e028412a823717ab0c3c47f4bd186360c3c11b43138e961cf41c08383067e170c330937f08d204c434d86a50bf217f42fd83bf253e0c5c18996072be600f412a87ad0e3608dc32e82ed08ae0264019897b02422e260dd967e934b582494f89459b8e381c1a28d448ec31cf434d874b0d261c8cb06865c8b871d2c39e81310b860f7a330c73d0e9617dc5c486610e961cd4b31836a8cc31cf43a585f7077a4b341c045eda652540a205c49708150c662fb85fd0082095c18c8214885317e42fd852b085111a62f6864702621cf434d874b0bee1a4c23486610e461d844a2854508a6178c66189a5133605e41c149a589b25f724a2c6470d2604c434d86610e4617dc2348cdb0bf233544cb85ed26fe1cf43a4894509b6111c26a8cc318762ffc36e86bf197e4a5433c80ad192a14fc29c81590b66161c9b780d1279525163b086470d2604c434d86610e4617dc2348cdb132e17b49bf87ad198625143c3854d192a587c0ac81571c22266c08280ff1c264f2c4a4c5870b65251609886470d261a6c39184bb12891d8609885f708d2336c04480850f5a330c2bb8c710aaa) (q (ReplayFast.packedGroup 6 0x17f4a2b8216942b17e45b18a15188a196c5b5436383420d8c1ea8d1c96231cf434d86a50e960bb458883808eb333040ff41a186c607fc2fb85fb1a265cac66b8dbb16da365c1238039009e010c6d5844103425bec6d787591b3632a407b8cc70fe25a4c6ad81192626026456083751b3231b4a6e4cc7860235dc3e38db30bee17ecb1a840f19de11e404896a88eb306846d5804f008617f42fd875901e233bc04c8033023229e61ec96088eb32db465381a11b32012c6dd8dab0882365c12380390eb21eec3fb8d991b76091c2fb95d717fe53b23acd6fb1b5e0594b168d5a834336ec6d584411a6e331c67780f114f21d640b4816b1b3e06846d7475996da365c6538d9903c2012c6dd8247007217dc2fd87b90f8a1d646bb8ccb2e591d666538d9901fa02843ac4a799b56331c67780f11a6e36ec2208b6d1b2e091c01c804f00861a6c35286931b3629e43918ac1057222746648a591ab6057c9d34ccb88f2103a664ccef0cc2272a64ecca71939331eb6e849d1b6532a66cf8dbb0f0e32a25b6cdbb16da367c66b96fb1b5e1e1c6548aa11b4532a634d869314f21c8c0da4b6dabea0d546d14a158bf22db45b147db995205321b1c1ff06c61f6c50a81ff2c2211342fc92e30bf617dcb958c1f0faa581260fce63095e396250ac5f925c636a42578c1e8fb70d8c3ed81ff0bee17ecb958ce31cb217dc2fc8a1f142a28723edc36303fe17dc2fc87db183e330466b8e63143e287432487d5144132de2fb85fb081e397c23c849d0442340a38fc5f70bf21c7a614c4352ab5307e66b8daa8e3f1c7c9e347db86c61f6c0ff85f70bf65cac2fc8a1f0bee28746dd8a158c96288a3edc36303fe1f6c50a8e6f10d204042ea81de942b12746608a010bc212ec50d87d5099628823edc1ff06c6104c25d87db142a5bec60f8ccb27a5307e39e87490a723374af88a16942b1a8c34989b1894e32da3edc1ff08260344433804327961f6c39e80d10e921cd4433874b00861d0c9e881752c225bec50a80831362336429c8a171cd6151c2f08a1a8fb7104c39e87492df6046429f8a172be23324286ce670a2e35ba1e8c4ed0a190d8e0ff836307a21f6c6d98b618bee17ecb1a47db808e17dc2fd8cef006a198407296fb1b66368c6d78c0719c62d848b18dab1b52103cb958d9f095e11e46dd81710f0e30a21e8c36303fe331c60f96fb180e338c69083d12c2258b49a285b90b9257c460e8cde87a307fc60f8cdb0fb617241e847db9aaa06ac68443d199fe0f4439e874b28ae0f343ed4d2199c65bec39e87490a7233262e48cc899ff350c0d58cfa99c717dcaeb4cdb83fe307cb088083010e364466cc5c903bd1f5634d86930fa9331e66c8cc703fd33660ff85f70bf658d47374cb78bee17ec207440b8bee17ec226840a86c732dc66d836303fe3364737436383fe0d8c60fc9b12c210d8e0ff85f9180e4b8c1b18c1d9cc212bc72b436383fe5bec2fc92e30e921cf429c8cdd2be217e460f85f7183a30843aa864b06c5337e2f08c1a99bb05d4a564cdb996e36da66cc5f70bf6026c24e94552e290d66028812106b1335e226961099ab172c667c109199b060c0ef4cb783fe331c65b4ccb8d4a1d2c6f84cc9a68a5842663d6110baa4d12661c10103bd33062fb85fb2e5532de6d98cab8b0e523a614c5f70bf230fc61c86490c9e50da5fac11b08535844043814283ff392c21481fe97db1cf43a4805100aa14fa559c04f28dd2766351869330c107fe0ff814d196e369c4ec813103aa17e4436d36d14c11d6e24c85a483ff07fc6a38cab0eb659a4b488083051d1d6e5f681ff1a8e2764726873d0e9239243ad85b50a7e2acc94f475b9c922fb4655804f03fe351c34d869317ea1d6c72784590e461e1c07e92d51c111d6e65b8da71c8e16ec07a8bed1c8a10d40b78cab009a17dc2fc96771bea30a4526886d2716090c3ad4c29809e07fc6a38c291b0a06a4a828cfe97db32dc6d38e4d0d361a4c5f6885d0896111c7248e4f1c8e16ec65487870e460f647044cab99563482559cab3072e382265ec4532cd132ae65b8da703fe351cb1681bd1acd2fd63d789d99c9a2fd42d681ff1a8e5ce46b38e3713b206fc6d349d99c9a2fd42d681ff1a8e5ce44ec4ca98bee17e465e4c9b82324c4a505c5f70bf2282a64ad66f254931b619f929e97eb167c7254ab38bee17e43c38e4f14ab1c6c33b49d98e7a1d2ca4147e389325aba194c0272ad10c060278c2884bb17e42fd832883ff39343f1830103fe0974b1d97331c951f8e72584298b8e393212ec25d0bc2392a12ec42904ba1cf43a594570fb70e0434d86a52652295439e874b2c16077a214c30103fe10a467f81ad195110a61ee830103fe1f8cb1d430184ba38240968249048a37d46468dc883ff0974b0487db1c8e09747048169025a00dc3a585f90e6a01442148bf510261f646368ab31a42011c3dc87ef060237241b683452d5604dc6c2810f001e07fc101835919fe0a346fa89e7072231c464a43598bfa17ec01e835886031f6c7238c6d006e10a412e8e0902d22acc69080470f721f145fa87d900a204b434d86a50bee1a4c2fe85fb008232346fa8301067e04dc087800b022600cc6c2809b19fe02ec142855b259a393c3918ddf05d61bec16489d8860309740968c8d1bea011c7048169006e17dc2fe83712c2e) (ReplayFast.packedGroup 6 0x536c4d2840f046d03560ff81fb0bee17ecb1a800106ae090409b80d503fe07ec60381a10fbe378c2dd840a8fbf068409b800106ae091c06a8239049621f44d283750fbd2696b268aa1184e34e243ec6a50bee1a4c2fe8dbf134a57d23efc5f90bfa08dc0d0840f1b8e06fc6ae440f8bee17f410a8aa101825812205c40b1abe06fc6ee440b80ce018c11c85f70bfa0dd469d8cf31b7a57d410a833f050a06b42054357800203541ab95f506aa38d2205d52b2dc50d5e0d08dbd06ea390c0df8d74826f000406a81a12c9205f46de952506ea26c4b248dbd06ea091c6ae81b71af102f673682471ba1000606a81a1000202f40be95251b1606dcb168d6c817b000466b8e53026e06840ff81fb180e397407a8e6d0bee17ecb3a8d4f006e54fc3f5840f093a02f4682413783fe07ec60380d503420f3cb2c400183fe07ec60381a10816068400080d503fe07ec6038c1319ae1f5c09b816f0bee17ec1ab80370f721f1420781ff03f6301c66b81a10b7659042dc816f00861cf43a48479093a340c0d68a3b0442161c692804f14b214fc2d74357834200042dd80d503fe07ec6038c1319ae1f5c0b7838b0bee17ecb1f963502fa103c43e83571a0611e43dc87c50fbd00060ff85f70bf6332c0ff81fb180e068420581fb03fe301c60980d5026e335c00087d7034205bc1c58b6316c20d5c56787b900da1f1440587df17ea352c1dd8d8697eb301c5fa817d10fa549426986fb07b235ea5facd4d1a6a134c25786fb1a1a34f407e93ee959f1f5c0d0816f07160d5c036880b159d2d865b081fe96c707ec0ff8c071826035409b8cd70fae06840b785f70bf600dc03687bd10161fac05e9635159f07fc6038d0309a61bec1ec8cf4817b06840d681dc80031f5c0d0816f071607fc60380430bee17ecb08840f00ea021c24e965106ae1ee403687c5101613347288d030fbe21f46c481ad017a08840008d250a2e29646b547df83525bb21abc037007200d41ab8ce88faf33041ba8d688a1b069c3eb440b81c62d8cb2880992e2904de0ff85f72bae06840ff81fb180e398c07a816f182617dc2fd8e59009a04dc68580350a1a1ee43e29611081e020c23c80bd0442023406e8d30826f07fc5b081fa81ab07fc0fd85f70bf6102c09b80d52c6a342a3ebc1132ce503560ff81fb081604dc0d08c61180e304c2fb85fb081e575c23c849d1a0234146818cf7009a1e1c2dd80f5029a166c06a962d19d200dc56740d59a020134682873d0e9214fc675851712b20352205c73d0e96102c125824d048e37ac6e096611919102e70a8249048a38046eb9663191904de20581a118c207fc0fd8c07182604dc28681a101da00d40ff85f72bae1f7c72c450d834207fc0d681a91aae2fd46ca4137834207fc09b850d035a06a469f8bf51af914360ff81fb180e04dc20581a101da00d46308c1319c61f7c705413788160684076803518c207fc0fd8c07182617dc2fd81370fae353cb08840f2bae021c23c8e532a4a54fc6c587c7035214323ebc1a101da00d40ff85f70f0e1f5c0d495d7029a301c2fb85fb2c22103c04384790b3621f4567804d1ad258b46a54acf8bee17e4036937b1016134c2668acf217e32ca567c649217e32b243ecd4d2a4a36223ebc7870fae068209bc40b034203b401a8c6103fe07ec6038c13035a338c09b87870faf21f49c54137826e394a205c1a118c207fc0fd8c07182617dcb23840b2c7e32dc70781372bae394a09bc24d034206b4076803503fe0134a9f87c7006a1ee43eb85f70bfa17ecb08840f011211e405e92b700160a1409b8215159d32de0d081ff03f6301cb23840b2c7e06b4076803518c2010c2dd8e0d049a28ec66b8e512a7e1f1c65b96111a4a01d452c960899af338c0ff4a3b834206b40ff81fb180e03b4b3f8a3b19c6394251dc091006a17dc2fd953f0f8e332c05e440b834203b401a8c6103fe07ec60385f70bf6584420795d7010e11e4a92967f012206a405e87c7081654fc72985bb1ca1102e205824d2cf907ee0ff8cd703f51d6613093588a1b02f411080911a4e0c046c544298d361a942fc85fd04a608dc960810b28350d5e678964919ed07ee0ff85f70bf61a4c1ab86a303f5102e12682471c1a59246e74357834207fc205835701ea397a1abc75906ae39ca1b1c3170e450d5e1b185f703fe1d241ab95d7034259d420587591826586439e8e671aa6395401b804d147636341ac853f0a1a10a251dc1a1147306e4a828d2a885317dc2fc8a3b085228e21b1c1ff06ae1d6420581a11ce60d8c664cd8d034e354a214c64f0c9603521b1ce5f0d361a4c71598290e460f3c1b143579992052421483571c55326e0288c9a8853336c3ac81ff08161a6c3a585f70d2617f439a8cdf0e46536c214836899bf07fc20587591cbe39cc71583d306c510a606380270851336e0a48cc990d207fa663c0f301da33d2660c04d00963782654c50d1ca931860b78b6d82da383a5b1c0f52cf52c76631864b18c126c66ca81b71ae9143e73696831cb10d8e65f8b1d036906860ff81a106c6143c43480fb03be17a435186932a0a26c23eacd8b1b2a1e1c6be450f83421d640ff87d507aa143a3eacc070fa9143e2f083db07ba1cd4352874b0bee1a4c2fe85fb16c658d4b089633057602242874b638e961cd41b58b632cbe285471a4b638bee))) (q (ReplayFast.packedGroup 6 0x5ea4340837f2ee214cc36588fa879b01ec03e86470cb654f44c380cb120d0e864a087ab0f5224d449e86b30742191c328953d12750e86be6891485530cb410740f981f24d9c93683350efa0f3c1c180790032005ca56984d033903e64a389bd26ce061ca30931b1142220c4b7945128fa06cc0d7895f12d602e4489959d03aa2602065c04100861b2c33f861c817f0c8c1d040a58f06005419682f680bb0c1cbc7405b865a0e5c1074057802a0cb4c274045864630da002c053009e1aac34f82f08007012c023954f21123d4c0528003008a3aa402b805b0d8e1b2c9668005210e42ec02e9091051a227444a82a90c0242dc24a90ae80bb03f45f9405b814a553c02d86c5107a017485b804b2112015c052805b0d8a4b3484380451d5211f44468905051a1804848871321750176025908900ae029402d86c5259a421c0228ea92a9e111c38c871107ca424485d90af051a180444a405b808e3d4caa7805b216e03fc3f6405b80b642ec154805c80b7016c02b80451d52000c05280471ea6012c84482550c161834857908708fa2234146909101fa0c7a02ec057008a3aa444e890d017221e202dc057008a3aa402590892a9e4b34002908721760aa44c6890d0c0222641f290ae80af011475480a500964224aa786cf0d921b3400290bb00ae111c44c90b70552243202bc0a50d9a1b2436780471ea6553c1f290af00ae42dc07f84e280af553c0259089014a1b24366800521761b3c0228ea9055211f448640458006011c6f48f52800b095422586390cf5000e0238f5300063aa407c80448007000c14290a1008e3d4c025908905ba42440528009000a016402e805b051a421cae992cd067e0d541af85ff0c2a42647ef90af257655ac40780b9282101160018285008e53ec7a94003a14202940238f5300063aa407c8099056621f40654003a142011c7a9804b21120b7484882c1014a001c001805700b2016c17e959b1006200440887f10f8a02fc0228fdf035a420c1e69099257655f419f9087055e574a022d54f113211e40259089045208d411780471ea6011401f88a3216e03fc04584e1084e10ac2b5802b2dd1228e44c847908fa543c8574899888e111485b847d215d21f60259089046a5e2405286cf11464db444c483da15e18f622283e4814b011c7a9804b2112553c6b98d7110fa020c05282e305ca20f435640a590fa020402590892a9e02940f688bf0c7a08da052c0471ea621f4040808300964224aa78d73106e08dc96980a501c122fe0238f5310fa03f484890ab01fe42dc07c8ea90102012c844954f1ae21a8435581ed24be08dc31c90bb0e460aa445f89b7078620ac47592c5113a574c146908690fb011c7a9804b2112553c6b9887d13490aa615486fb2121269606d802b0052028c05292d32faa109a43ec0471ea6012c8448d731ae2568c06e483dad4654f49e1463b81461ab2154c04b2112011c7a98d711ae6553c31d86f5009642240238f5305ba094407e82a9063d1fb622384e285530aa4850463b85ba5a1c31d96248fcf55f4a8996aa8fbf1bec22093f68ac3020404296232549102ea6a80152da10f5e4208a2a83c30a64a18412b8b4a61942cf4065a46e12bc918400fac120f6c00740619bfe03a4695400f801e04dc3a4874b0bee17f40f08065026e0784007812b026e003c6bb80611865078609b800f07ae07846d543d7826e03ac07b8d13193a366a0f0d5371b6504ae01395791b6501966d580eb01ee344c6cd809900c25acca6d812b050a019409b8d97194e36640f0806301c60cfca6e95630fd90196b01960880c300f42fe85fb1565003e20580ef0ac21f7c41e871f04ba003c6fb8d6101de37f428b81371b36038c20780ef01ca345c071800107e634f45918a2703564fbc6bd400fac12102c0728137001e329c1eb8d12801f582441e81a10fbe1c7c12e813700c20194031800110fa0f5c6d78d9917fe36a41f08517083a1f9c417800f2d3121f6b04813707ae356a38fc73d0e921c7c29f483d881603bc07881371b5607fc6fd47df88161f7c07881371b5603bc1ee8dfa8fbf15840718ccd08a6158420580ef026e038c6cd872109cd158620581370ac21f7c2f285d71b651f7e07881370bce36aa2b0c40b01e204dc39e87490ac214fc29e81fb0baa36aa2b0c40b026e1f7c43e883d134a15846ad85df1add26966d785df1ccd20f600083f30d461a4c2ee84a88ac316e407780e5026e018403280010bee17e42f48d131b3636a40d08ca707c2145c5ff841d17ca323c41483fd107a158243ec40b01e204dc6d58e5f0b9239823efc5f90bf610b238fc4472c3d103e0bd81de881704dc6778d09081e102c2e48d06881f0604b04440b826e33bc07181de83ff0f5cb04413781da039c0ff965119ce04dc675956d036e33b209bc0ed03fe04dcb2881a11a16039c6738ca719e607ec6808625081e013c52c840a881f00042fb85f90082261c3008cf0881703b40ff8ced03fe03b40dd8cfc83ff039c0ff8d1f08160d640dd8d108817347c0df8d0e86af0784031969883ff02649b4813683f717e42fd82ee8343115438f413781e603d46338cc71bf60264abc8dfe81ab08e4125824d048e21f46f540bd8bee17e452a400183fe5bec0ff85f70bf65cac0d085f70bf217f40008239026e035473680bd0496091c1208dfd1bca) (q (ReplayFast.packedGroup 6 0x6403d8065063e01f423c84e3002e036c01e82cd05860a341628e82859b099c03b820f003201ec032831f0dca01f423c84e31bf2328a132c065041e099444d42c5807a3bac1658f0880cb06341078265058a12f44bb80d700ca16ac2d4895309ea2592032c07700fa083c23c84e3031a005c00c80db007a0074021954d084e019423e8e88858b083c1fd807700fa11e427180170032036c01f82c3058a3cd41a28fa9079e3e8a162c265041e1afc03b807d08f2138c16282cb059a2a7c6fc83d31c410b16107807700fa11e427183fb1e1e23a41dc91fa8587083c372807700fa11e427180170032036c0208dcd1f125624166919c84cb12fc35a86e508ba01dc03e820f08f2138c0c680170032036c00d807b0e021bf432382650966348c2098a9f302e0b0c11b8f9084cb12fc35a82cb058a38e454f418d841e09944da892d0d6606344c084c52f9918563678614831b099410789b5125a0fec0c684c5898a26f20c6c2650d66006446286d9007a010c37e818d097612fc24f8912898b099400c88c50082010c323865b132e19b430e89130d9a4d4c17a88a0831b09943598019118a1b64aa086fd098a12fc4788913064609ac1d2859b110606344b544c584ca006446282f305ea228401e8041098920060e081c920e11b7e1a2910c87f7083c46a8019114a099446f8077002e01f43d588d101b6139c46484c301ae4f8c1fd8fc7119e16b446643fb84ca237c3d588d1041e235457a88ca873f1df49cb420f84ca1ea44a386df073e20041dc82650f52228413389bd066a203c00c807900ee00fc00b804100f601f44b7945112be036c1fd89a7041e266c0fe93bf202a0b2c79443fb8f06006400d807b0c4608dc1fd48018f521b7c407826530be23c236fc26500321ea4462439f84ca0e7c3d489bc873f099440087a90dbe00f4020883b04ca010c03d88a1073e49dc34c862110610e7e01e80411076099445088f10646099400c88c504ce0f041cf46df8f521b7c13288f104ca220c00c84b911891b7e020880f0f52099400c88c500f201dc021807b00fa49dc34c883d10fa266c107861d134e191c36f8b1690fb00f4020883b04ca22840fe8041007a3b6401f901304ca0f6c88881ad110520f601e80411076203c3d48265114249dc34c869d0032231413387390e62005c00d807b07020e0c11b820f132e07f48c791950d7a4efc323878705e60b2c391863f232e5a347c2480f84ca20063d488de8feb1fd44be4791835a069c75844958f221252032c0651f751fb600a95948f23196c325899c8e27409477381ad22491c461a28ef48cf70054945466d8082010cbe04615afae1292132c615078e030c13244e1826a5142262c3b90569099613280191282260c4564265898a016c00c866d0eda1dd43b988c111b2256c4d184e112220994476931b113e4a744c8820f8d8a083a270c5f900322304363820f12561da485f8967185e1382336d4990c2b006446087271151140e734834289c34ea447644c5803222f437196eb036909961e18f0e841f0104021866c8033083c33d801926da185449d420f803209949b68727041e191ca9e8920841f0064132876d0cf61d4c9b685ef098a0a14bdb878b0f120e2c281872f06425cf410784e08cf700649b68265003230d43a9876d0e2219ec32387890e26600c49d87ad04151c4e13280190e4e247a388c01904ca30d439389248cf70104021953d133a261c362861c898b006413296eb0daa1b842624265807a01044a08265113e09c49d08307036a0ae436786cd122226449ca864930ce268a132c6c1003200f4021936d134654f411a87810c8e2c4c46c86bd1322600c0da86d526024c6437e872504ca1a6435584bb0d1e1294495845d12211856a9e82350f02619c3238b1311261af446544f380924fc2270c8970d7a234a262c9252742223a24ac651130d0f964b2865b12c50aa68048ed10356433a065c1c3210501768638f7320ed015e80597ef21a101168ae97b9201500660658947137a00fc00c804500ae0aa402e896f207d0aa601f803d110625bc07cce95200606a47f5405d839e17842798980808b03e40658947079e017419f804527420efa0d2c16d206501164de83cf00ba0cfc478804507a626d41df803d008209c4c3382b9134e1b343b78cc5132d017646f832d186d006606589bd01f223c40c380190f5a26d4359805d079e0f4c0d283a5008b0c8402241a5807a0104132868b04d24c6445089a705725d4434893a280bb015c02e88df288a228200cc0cb137a251c105807900fa15dc07c81a5092a0f3c00c83e5055225ba00cc019002e161c0d14495807e00f40208057232e3c0481e805d11be22841a2828d23ce0f648e443e5807e41520d2c0cb137a251c105807900fa15dc07c81a5007e415c11a8781162625ba0d2c92d00fa006400b801d134e109c923841712be1e0cad481a487431deca7c40cb8742032c3d481b50f5625f44958af5217e256cc268966879b105c97940cb8f520e8403b803d008601ec03e83cd2f121df43d587f504160f9424a890b01961b2c930977125621ce425296df22d1125600c801700360074a0b84c487cb01ec03e8681131654f42bd899c879b0e84c1f83a1079a1dbc32893b4879b01ec03e97890aaa1d5ca6885bd09960f349b2879107162484a9e9261046a) (ReplayFast.packedGroup 6 0x1804496495b807e52a45d8403f807e2df42618b7692a70a34780494b807600e401a8eda928f090c9d341a3ada65b540d14941a0de06f47b4493d8c0210f4a75493b878e2ae249ac3c1158d24c68ca91e5068a40e2496c92d155124be2c5819c925b24b4555872714f50cc61988214925b24b43d58a9c925b1ea45549481154e24b45458a7b2f9a194455286ed2b564f8c54b492d8f522aa4553854d29a229ea495d2cd06d924961f980008c93192435e45138ee2524c31385130f111e8610a83688eab1d5c3d046058eaa18143c581f107160da2178c6ef04f608d49b3975701420bc2491c25b04c20db232fc54d26ca194432f492182262d7232fc0f50f1a1e2432f94388f975bc423e87ca87f709ec9b3800507f51a161db8684923f0cb41b4491b806e059c07987b68fbf092c3ef4915825a0e2c1b5420984124caa339c22d0ce66112489c6c301724a62488c46d07e1243e01a803b1e2a3bdc3c38f10921700d401c803b006e4064746849d202d24063af89009213026c0cd4907889a138a482c103063d240e3d681b487a31d7401d803707a1240601c803718fd10a61cb83de802f005c21448fb802e326a47cc01714b1236e00b88da83e7005c0f94785802e1e1247ac0172e91126e00b849a85c3005c1704559802e1562478c01728a523b600b932291d3005ca8640b1802e02c2382c0170e09238e00b97be91bf005c9e743b1802e0ec246ec0172ed5236600b974689bb005c26e48d5802e4ab2469c0172b41234600b9500919f005ca2348cd802e4c32465c0172541232600b95ae918b005ca7248c1802e52c245fc01727990c3600b830c917b005c95348b9802e4eea45ac01711b922b600b92649157005c99248a9802e4c7a429c01710a500ce00b80328117005c04548a78f2e1e540cf4277857609dc13a819a914b07548bc48a38de21bb411b488b802a222a358c04d18511a16197892e83271ac40c9428b8d0a0a2a450d601000109fe053827e868f1d7c1a343cb8796193244fc17503bd22760ba8cd891371d5ca344205847608121d0c5ad074122663be882a912f1b54b1744fb867213ea44ac0152545224e00a91c686d300541b4436f802a0dba1b5c01506d51da600a876880070124001488f802a54ba185c30b04520b9a446c029300d222e196966491131e04ba14883878e4cfa43ec6972ce121063c096de907b00eca06483b96ca0002418c6b52f790ed613883b4901f005c22b825f270119b630a83ed8c720fb230ac0152d4111ee93c97ba881b0e241c081252e7d0fee00b81990d3e60220d8c1b91ea101f60d8893100e2013c03a89c1129615dc105807d1f9106c60d8847b07f611bc20643fb8cda18541fd807100de013c0ef886303aa01f47be47f58382072483e440d80de007c0128075081a0fe2336c6150fea0fea0d8c1b107f701549ad936d1246498445541b1901e185423d804f07f616d433684c300aa06c4487946326da24220d8c4f700de007c3659805250a02b40c381b1254a130c2fb805510f6518cc20887510ae1dcca4c480f8c2a1fd602784bd0cdb3f1403ec055009e014433684af00fa42c2336c055009e014485a807d839201f232fc16f02da1e3230ac841127111ee2d9847a898b42cc25790b68967013c0288495838206fc7a9447b809e01447e690b9039248a2205c055009e45bc7bf84af22cd0fee02a804f0ec909fe00b827f28750db600a836c87cb05dcb4a9522869f005c972934c8667005cb7342cd8c02141c5a242c584b21d3c1a7952f0c221a04b5f86e70cbd0b0e01a80e50f6d0a46b5780c905565af2132c083010219fa107c37f29220e0a0c6c76d0ee632ca03ed21d1f6612bc910407b887211049194079806e00d4745407782fe102a032c01730620bda02dc6d7097e4cca021c6b704ce0bd41484041802a0ccc1b7403f899612fc5c3403d84f60ba200ec01700a24e3a00bc05b002d006e73e81ad1e5900667b682cf222d005e03b807d041e06343d584e7008600f400b801b1216128c24f8019117a0fec92f985f292a23a200dc01b00ee01f4107818d0f56139c00b83fb003200f402080430dae0074460814d12221acc261803f0c8e19b44c887012e0e0bcc30a889e803b006c03b807d041e06343d584e7002e006403c8041008601ec35980650c8e196c00e88a71202240c261861d0aee23e4366820b063e222c17a91d6803b06343d5801b0d66019432d864700ee01f410784e700f200f400e804300f6128c3368971092a605c21295ab27c60f92032c01b031a1eac01fd7cd0fe9006e107801707f60064454892511ea24ac36c801b2a820bd4447931b30be238a00dc6470cb619b448f4017831a083c00c80410086005c45489250d7e1b643d5891b1256132c00d888f0dfa191c32d97cb123d006e00c80171152083c49286d90d7e01dc03e847909c600f4021807b050a099c17a831f1dd647546fc847b0d1d005e00b8019041e22f436b84bf0036222435f845d00ee01f423c84e3008212143808289051a3734347401b8032083c00b88bd097e1b5c35f845d00ee01f423c84e3031a006c020807b007e12c437e84130c8e0194c0b8237117218948c0403f80860fec02091a1007e41341a291f1079e4812032c0190082010c32386011169005e132818d041e005c25f84bd0f5625da00bc077041e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc7a44d77854e5dd2698c25b283d2b3e89d912d04922b3a02bcd3100ad265e8809051034e45b20d8cd77132e06c49d74ddf838a3eba6eec1bf03823d126e8d08103923df26e7d101036e42d26e6d14d20fa07148664dcba24a07148604dc99e1206b48224dc7a246371c8114b6396c63f426e3c1ad1dc911c624f802b08e2422a6dfc3cf06d936f678181a921e136a682d81ad1e4536666cc912c9ae724ac5894ced99da452a330c6611b523fe23c8cd730f2206a47484da9835a3b0a6d3d0f5208606ac7834da5834e06b475d4d219a423ce26ccceef035a40aa250c6930d4612826cbc6930d4612a2198c33106d5362ebb686fb180d0cc619883669b130cb41b54d87aba6507c1c04d858f5615b24c3c98721e12e1e0248b869afb0134024907a9af3020c03f85729aef265c8364cc183ce228a65bccb71982460c12391be959f402c769913b22da43448ae916502d201345674cdb99b645b2698cebf1fea06a474f4c1f983e34c26b9c7911fcd35c675981ad1fd133b678381ad208533a6044954a8cc3069c0d48ea288d31984677846919d2069c676498b84be262a6b3cea7035a3f726b2d08122a207148684d5f858e0b2c7b54d5d835a3c5a6adc16d25cd0af634986a50579356693189089a9f0a6415586ac9a9b1a4c35282ba9a970fe40644d47a076069c8764d458d2e516a4c2c69113092fe632d865117f1301e8bd910b034e416a553cc07154d25ae3c9866f1849259e37a896712d6130c5004d3ba01e3b5c0d590d49a731124215429b8536513269bc1ab1d9d34d613894349a471b3c2534d21835a3a1a68fc32d06d92ede36a8bb689d313a4c0b4d1da30a46dc1a2902289d3148caa642b1856213a268bc4cb0299343eaa6867e8dbf3ffc36f91209a171acc37e4d09809a012c0238f8e854353fc12b82a1283e1d3a682c037007600d474c4cb3ae3a54c46594cf7a78218ec06e4c6198c233da681c1bf037a3eba5c3c04d170d3406124824320212a9e5538fd302c6400267fccff037606dc8464cffa1be06fc8304b2f8dea2cc42618b2e99fb2c3c7e74cb7998232da630c0f318c133de63080f701de3b3a67ac037007200d47464cf3837e4122678d77f1ac92b065af8ac112591f2e7c087cb210933ae22493e08f9707248aa407b886601ea02ec7cb00b9074e34c81d299cf1df41074ce3884a605a66fc1c52189336e89686fb22f533667b081bd20cd335e7a687f521492ffe07a84412715159e0798bfe80bb01742b38f570392417a5d8cbb117fd332e0db81bf21f9331e3bd954d198d301e0b38c06998f4b8c2a14cc5848609248874bb181ee2ec2660c24b048609246569192996f32b43e64cb38bfa1d3a656c2392bbe2aa23e6c245049a4632161c2c30f9a5422653c7ef0405328e0298251011532767cf81bf1e85326e64d90df0392418264dc1c703864232647c5bb23bd04f601b813c9047093441141a593a2069263fd06b037e43e2553c16902ce057c8394aa5954e2a924c5c04f13151f2e2b387cb038206fc79e4c6198c203b407a8eea98c33b1c078912897eb2fd47b680e51d8d30de61b8c6718c1309e6138f7898cf03c40758e7898c33b3c0728f78986f03b407a80e71d0530a6b4a87ec984f1fd48a64c13837a3e72603c16d02c23f525ffd4f729ea3e6a296c44d0a592fd607680e71cf914b6082852c97e723741f84b45a00e3f640de8f349323058c4c84adb82ce2d1256bc27d27ae0baa4b7c6f515ae25bc56d4bb181d23de2222c055088a022a5d3d2550b76496a5c3c0471e95257e146895e96cb03a40778e7896c706f485d4b61837a3f7a5aec1bd1d512d160b5815f20fd2c8e0b0816f1fb52c5e0df8f54961f06f40e090ac8a5b5b4c2964823888659723ecc2c705963caa286c77d065a0e021ffc3cf070500260b395570a1a1f64004882307fd15d60bc85748e771d1c39d838295cb16e43ca859f1ce12b3e21c938c95731e4c3ca85b095671a4c35184a495572aac8dd824323212aae122824923112aa65548aab049608f48d94aab955246ac12091be955308fc126824923612a9e120824d22312a9688f823f227d003602384af0866003254fc17903e52a7612697f091bf0cd446f44cb836a132c2618bce952f1dfc29f4a8b9ee243140e1907481f33ad407c47cba0ca431c0de8f5e8acf159c0e381bb038a3cfa2b3c05d037206dc7a340cb8022032c0db8f528023434c0658f7e8017159c283800b00221f2a20dc6c104ce106a53dc3f100651aee08186ba94b3194426b4a55802a17e43c0953294a322a49844333830204241994a4384e228ee2fb86cd0d592826c2b88c491af09a446b4351802a0d424fbc1e9042527460b5816f02e240024e0c0a1014e0bb24dec4552a1526d621c97c50999184e0f392e100a6114430992cd052e22a4b6449b182425cfa4d3d57b2b61032e0dc80ca934b0214a0e49a3a65e325a4cecfed218e06b475b499ba2a2411c0d390fa932f052c9d781b7037a3d9a4c8c16902da3f4a441c9ed13be220c4e8498d835606a4802498b81fa022a4c3c98713ee062c5d349878312065452149819d423bec1a28ede92fb3c8488481ab20b125de028805306fd25c60298255011525be58784bf15c925ae26584bd1441259e5288a09097e286a4b2cf05208206b48a44963a4164104283921492bf) (ReplayFast.packedGroup 6 0x11c7bb4f299e5206ec0db90a49e5343dc0df90689e4706ec0db90aa98ff517c63f4f219e4243e40dc8fb09e4306ec0e08f6496c32d8479d4b5d9daa2d747444e8b9f6a42ac0de91529ba33a2c6e8981e969b0e5c5a6891e9e33151c51f4a27944e28ca78ac1651e293c5e126953e944f15345134f11820a3c44b5749c7939a15344e34f1582e241ca789c16d02c2425a4a9d19712a6472277bcef71f913c46a1883869e13434c0e290829e0f546493b44d989b23ada77bcfc50b763df2778c08700fe139a775c2a307bd1f8639887e09dd3321c51f4ee788de137a771c1052a353b86041982299fb08d41bf4b2599fa2c92175c9f705d53b7e00a9532974f2e9c8bd4edd837e07047a74edb85ea2bea76bcfc9038245ca411c17110453b460b1907e95df2bbc2aa854716012bbe57c854d15dd3b3eb9795d09d8f0e5c4454ec3878e274a760c02928e13afe2da92169d77113422383f085071ab4b5e82829d6f0e6c1cc808a9d6b489491085bb22a13ace90991470b76483a758ceb122f124f626c84d50115091e123893c9d63494c2dd92589d4f046c6124e99829a02bc4bd8e9917253a8e82491ef068a467a750cf7f0392420a749c7091d2536466c88db7037234ba74dd02d035a3bc26b3cd67210134866908f7c97ef3b8c80f81ad22352a8e5fb80b915453a0674d900d1daa06ac8694cfd878a33f273dcea11c7738ec16382cb1cf538ee71d8e809d431f640d58e9f9d3e0b1c1658f589d3f3d7c16490da8fb31f6480e82c91e613a6e74d8ff703523a8274dc1ad034e3b02538c345051a29c2254c6c70d560a040e984a909b24a9274cd3a915e53a4e38a86ac9d23071c0e4906c9d1b115c22987229cf309a41d24d659cf23592745ce8b037e06f47d94e8ba15207047a84e799cf206fc0db90fa9cf341b40dd90a89ce342dc0df922299e733cc7ef4e6981e603b47784e59849609248fb4e41800210f42188e5895431a6c2fb86930bfa2a842ad87229c030d641c14df59f9a06e48844dcf98b20bc45784d93a87e28a2687c029274933f61e38ad0964b2f141e08b2485b74f0416d4cf7a2f242e40de8fcc99371acc38044a387a6128a305cc9b1c81128e251860b0dea33dc3d784572dc25ccc0428d0e99ef1bd430587af08ca167a4a0c14d015e2f5a382c1ad1dd1150e1f084310839032e2cc84750e0900460658941002113a696f859e894739c425185a50c15128e30586f50f5e1dec274852702f21e9cc1b84a30a4e1484b67812b0242174c04d83b9033513a637a87af09d216b42cf860a89d31bd430587af09d21dec67e85430892147c6c984268a8733dc2a14d9380565b3c09592a507725e3267ec6f50c161ebc3bd87a70946331c67bc4f70b3d336e6c98db8996f0ae41df4a898242532a4d5c4f72509182e30585f90dea17dc33b89ab1511182e30586f5107e1eba567c8e90705182e30587e50ef61e4c1ea8e712d9e01dc567819f1cf237e4b70818502f23942567cd8b00ae5b84a828e8a8c171f941ea8e71196e5b840c281790c1639440cf460b8dea115cb7080850cfe55342918179030a5e8c3c9877b00ee33dc726860d0c161b2ca8294f3159e259c6e74cb7ad9e0f547388cdb196e39a4c1e8e0127de33f46fa4cf7ad9e1e4cc1e87a519ee0172745c17900b93a1e171837e9cfb04847284e79833e0ee42e94e718dea26aa67eccfd0df62002734c1bb036e32dc29390a8881b1d342064e63af0245220d2c1670349032e0c380ca86bb02841ae4e618d665f3272bc23b29d90b8e05182e28957057c25549078202241a6f2c1271bc939463be94c69c9f05ec6614b2382ce2c8a633c0f518cd11b611d9656880f11b42034cc1849e330247cc04f11f10d3e4bb834e88d709c42354bbb878a2eea3efc0f70fbd0d263af83488ecf1b4c3b348f18efe23c2720cf991e8207147ad4d939c8206ec6c94801b09620047a081bf1ed914a6109852899fb33f43e54b178f962c3c58b4b55ad7a2d52726c52700b9392e02680471f7d39263ae850a9c8f04242734cb7a4a6478437d925c995b32b465b4e458f2e51da71dc2c91dc11f3655495d30f9938e67968f95068a3e0a5aacbb12549238e5aa88e29c6f11043334e23a4a63c8423e923e998b3314886824522410b8e17192c89abb1a0433b808104aa55d406d4bf99aba413a5b3cbf916cd380670091009c37386c07a80f323b5386e89780f722dd37de0868df69c1f03d40738fc69c1b40fc8a381a721e1382e816905d0df6414a704d1cd24361bec9084e01a1c61bec88548b992ee22e26fed53b2f0937ee0b390349b5336a48b64df99b32369437d8cdb1b5341440d68f189b17362c4cb484d82820e0a0f6c02903da21325fec0ff28112d9e5b38bfc920f58acab44497892e241a6d2cda922f52d8e5b1917c9827182c33b4bf5982644ba5b2cb6517e9304e60990909ae335c40d481a71d2534de69b8ff11b4a433269bcd371b4a06a474d4d379a6e401a6fbd615011500fe01f826b12dd37d691087f51f8937c62c6974c86770cec0194de581360ea40cd4dc99b924532619c46f0b5d2ec6367829f0d591e463c88ffc91ff30cc47f4b6581e62d922b3c5671761377e6ef90691ec6072487b4ddf9bca377c7a64de5838e070c8524de3ac9622e4bba4dbd9b7a451a6f0c1a7208533667ba8cd90372)) (q (ReplayFast.packedGroup 6 0x261a77fc7a90b652cce94f83fe930f067c75989868c7718ec5994705a04e1c148934eab9d56421271dc2cb058e38ea776ceed22553bce779902f035a44c275cd049035a454a272d29f2c3a53540a4808709c92b3e3c18ace84eb09d4a184e9da0763bfc0d691429a773ae47f781ad21950aa674e82a88cc3198469d5011b06e129278fc1ad1e3d403e81291b9068a461a804c55d274d1cc63988f56a00f00ec01c91a29f5718e43b0400d9fc647fc7d59147213e483c8cc920d05960584121800c891f05240a3807f2e6d0f9e24783e6a00b0f3c1ed97849bf740140b68dfaa00b44ec0b4900a9c7738ec7b548b5aaba129c45a9330a0074dd4a189372a0031b24bd944e589ee14ec29e877f09c93bee77d90369fb71d3429f41558d8e124c0aa92e28c770b1c7ed448b891618eca884fff85ce537cb594ffb8f06083a7f9c17102d240f277ac1691de93f3e7e792149fe3585c1584d49ac9e242c6a482b09b3b448c6ce90029fcb011c7e94fe18b7610e4219922e9faf1e5cc154d9d806e4e9a591c6f522ae4e9c6ce8d9b1d252b6e5918ada9fa70b2c9fb4ef582c63f5a644cc890f0e3bd2776d029035a3bb2762c6a31e113a3e7478ec49dcb0a7c15986ac918b14ec02a88c49dbb3c0c77290f0926f3b74220925a808b3df48b2915d008a03a441e4933815e31923dfc14d015e24cc49b87be9f8716ec82a81a722093ef621f843324893ee682781a721fd3d5601b80391ff52b6e56d8f5502ca3f4a4e8c9d11fe2494421e92349f0f01340238fa11f7a3e1c7dc89931f853cb631982649d7b185c3b444d38df6134a755ceab035a3f82757cf2d0c72099274eceaf1d3a06a47f94eaf835a069c75e4e8f9d5e3a3c0d48fe49d5f06b40d38eae9ffb3ff48b5843b22b13ff621f843922b5274621f8ffc834b06944e88ffe9fcf3f9c8a24fe3806e00e48094f1582de3c525c2cfe304162e642618b849fff44e479bc16902da4022742ce851e6e3dea7fec439088248f27fcc435087648b27fad57d1f0d3fc621d84432471322664491449e8b01240238f449fdb450487581a720713cde0d68f369e0343bc78081ab20793fa67f4900302d645127f5c43f0872481a7c6c04b008e3e327f4c16f02ce40f26a3cd4722853f9ec2990ee9d4b3f5c83181ab1d4936066c08da29fc706d42618b8c9fbf43142dd90ee9fbb500479e8fdb85963e327d9d0ed207606ac77f47118e220a3486c41ed83ce07b27cbcf9723cd322681e81ad1e0126b68f489ad207d2afebc28f0b1a420f4c7d94abda1d227e43b78c8895772afc55d90bf15793bee89e81ad1df53e8602680471f411efe21f87be9fb3439481881a722653f5679781a71eb92cc60a4814729aa55c2248c49116613e5e81e8345232d2cceae78f96965f43cc82081ab1e0912462dc8b2f1665078608181e109213b960d5903e8eef408c77281ab21b90f363bb83cc9e3b41548b981ad1e39305e2a38c169fa319447304fcfa42216ec8a44fcd898612d264dc2f519353f162a687509db731ec76d8a869f7746f48c5834520593ece1658d989f6358749d94f39834e3ce27d7d53d18b13bbe89690e303523bba7d4d13b2f3640d277cd035227606b477c4ef59dea5bdc8994fa7ac3a5e121a6c34d063d3e4613d931897371bbc17642938d6e0bd413382928c4f1db43ba8ba2882b1d743a98b9a84db49847c894ae843f17c435987530ca21dbcaa097510c4e1bf4be18789047a105426384ad02e21eec34787f704d609b410f4f9f83e21fca7cdd30b156d3e6613492709f2b05340578af299a719446694f91829653627c7d76907113e2632d86bc800b11d423980050065016e35a805a9f0b60746314f838f0208d458946718dce1e043389547088e0afa7c0c6512a813b26b16836c9ae335c47644bf997f24592766c7530f113a5e9668d1e9bc343d46f0914a999333246d9499daca6368a115c22b2ae926364ce898d1d9a069c74b4ec9a0023b240d590c29ef33a6c8974f1b9e36414c0d6916e9eef11bcb454f759e1636641658d209c771f640d68e3a9ee70b2c16791ae9ec33d849014f6d817226027b2d0eb207206ac77e4f619ec243d27b1cf090b2d3d860e290a29ebf3bd481881ab21c93d6e99883be9e131e5434b869f08de5dda665cf091996454a7acc7a91de13036606855518413d5e4bb8ace9eab2c8c56d900883d307a44474f519e4e4012796c44b2d4e25c2559c00107e62aca794c8c90b2d3a5689d900b068a444a6f8c1291be100d601b80351d29305e60b854d18193b6612c82129d233cb474847119d2a1c4476c4dcd9e523732748cbd30aaa2fa20e1ce911f6642a40e190fa9d233a447b381c51ea1132e26585550a9a31442618c0c967f2cfc2aa854716a12cfe59f854d16913c9e79381c71fc524963679487124a129263fcc7f219e453c0e2907e9e9f00041f98d969e973d2c79f81c51ea53d3652182712bf13c86790914f1e42433c0e38f7a9e97071c79f4f498d2e1a7c3914f478382071c8684f43813237a4117803285d7574c1754f41809a011c7e04f0999963c2279fcfb521fa070c8554edd888610fc92a4ed79dae489208bcedd022d3cf6163823d28013c8e5728490874f3c8c0dd83a69e4743f40e08f6899973c8c665906e9e6b2614aa34f318d321a843914f2d8a9a151c5ef4f2b809a) (q (ReplayFast.packedGroup 6 0x47a4bfd848a83d30ed40f48a3b014e23a238ac3d5060b0f7c03d83051212379409087a307fd0c1638a8637008a161c2c7807b0b5a1e541df87a52c3a348c1428c611b323be46d48f0b0492345c248838d0e36369437d830510061cc454e8979124e12f4486473192ea075403c471b92b63be412482850e36020c043842f089611449f794ad1a0a2e1c7e1471b92b63be412482852f1a10945fc9527009a10cc2fb829b19ea3f0a38ac637008a161cbc6807b0b5a1e5477884df295a0efc7a786cf0f461e94a838f568c6f1ea403d4617886210ec729448d8eee1bec6d3446b836a3c043c38da684ef2a5c2da407b80f61eba0f4d5cb046d01ee03d9457008a1e540f482770202227c666950508d60f5424685830c6e533c36386168c6f1b2402281e904ee01ec080848d0b060f542358795113e541466694570c2f16d4801837f03db07b411b980d0c722a5a246d36b1e12470a235d345091a470c24c95f684ef07a437a807b1fde11ac7af8777006a092413b8fb301ee185c07d889f199a3bd4780843f01be0b049fb80491d49185e3bb8fb301ee3d7c12480350dea134c30b80471fe63c0421f8fd31ec9185eba08edc89a73cbc73f81ab1eb909de23581e900f63fbc9f281831e023d7c25d81cf0e36369c3c385c1029907a603d978d03d2026c080889f121200847ed41e99a1e01142c3978d00f64d14a2b8fef03d211ac8f4821304ee0b34245c409233240fc8e58f032412483c23e8a70859b1b1cc02427780f64f94038846b268a515c46a80450b0e3fbc8f48cd52f1a1e5438a871b0e1209dc43495071fb509de30e9199207e48249099219068a0b320f4c0450b1a163c03d94570f2a1b2445e971909160f5479a8277056a2f340f481212b1e0dfa245c07b008a1e54a2b88bd0d9216342c3978d27ca01c42358277056a00b401382170e36122c7bb86170f0a16d2245c07b268a515c46a978d08121cc4aee446b87aa01ea1b8c6370ced01f64a29629037657ca03dc7af008a01ec2c3858f0b6a3fbc3ca86f506e23664bc28ef9077e0924142846b27f601f45b2871b0e120c146d2880310220e4c78e852728ba1494291863f1ff501f6bc283bf08d63a649fd82851b323be412486f50b6a31846d4807d2d7614cc0d28f1d087e16ec7258079274d11ae36486eb29be261c235407daf0a0efc03e86c92f1a122c15c80a7159d122e1df848b2a8e585c14d448b8dce1e0c1bf824f041d0dc603d848b0b690a7614e8a3b06e1122e48481210042026cbc68ace82ab52fc803407b8f5e01142da84f71fde1e5437a807b0e2a1c6c3848155077e0a14269805708d21e446b886610b4a6104124848b16ca0c14401881107260aa4293945d0a4a148c15f8ffa89a704143ad84d282ab03e43ad8e0c80f73fbc022879502aa5b3c03d83bf0d92158ca828d3501be4f0423493268ac739342da44d3a6d63d8a03dc5b502aa148cb6785271fde01143ca80f91c1a351ca8285850b4a01eca18899d13122a2c74c407b9fb23c541248e0d01f2127423c8b8729ea2a9c37a828500f61c0c3358d490fe210e466c407ba9ea3c5418288091016378403d856309a519ae3818ff08ac753d40ea8d9c82ab1bd42da8fef008a1e541ef83bf050a1b240aa85632a0a34d402b846905521e446b88c611a6e0ae42c285a5308210fc124829b094a037c18287032d2e200c33085ff105a1e1c33545638a660efc14281a50dea159c9ba8e990ac60aa43c88d711a6e10fc2dd82491e25158e1df93751d32159c2998285034a1bd427b82ad0ac634045aa85a50ffe4dac2cb89971e12020c20494f3122324443f84b55855a1b2414281a50dea1e5423789ab093a0314a798b550fe30c149d388030fe22ec25aac9d112221c0c7fc8e5d16a92ec60268047000e3e847fa8f3292233f847fe4563877e0ab49ba8e990a66014436484f70f2a477455585850b4a2ec424e856312221c0c30e87690f0905561df86c9050a069437a879500ba541469a805708d20aa43c88d7118c234dc15c85850b4a610421f82490536129474c83050e0616ec401815500f235f43de4d01998a09246808243034e435a78ad1232046069c86e4f1380f23cac9d34ed19e2a3c4c7689138a00f1da49ed4a8b83aa2a2a7f7c147004e00bca11929f1fb72b3c2da4dfb82362422251c4a31b0935ee083840e9a9f4b1c2134d3d82024fd210dc9f72606086a67ec17b15734a7c42642ab8556040c55c97771866353a555cd3d1b36069c6bd41c38386339a022c0450b5d22ee2cf8cc88247056c01681232b3d0fae3a583fe85670acc55c8ee518665dda0e1c0851099011602281c3053f5b3c66641c3808a0f6c1ea85b31176070c94f819f053d070e9a2877b03865334b918cfd07d5261e7a695d287d700ac21383ea91775414080889f038511de1da82ed04fa5c320e1c19f0b3e070a1f5cfdb07050f9e45d93f6853f167c76e4045833e167c0228dbd00ae0f3c7f740458b3e067c4c383cf07a60efc14f8285055a0acc77f87af0f261e947f78cc92d7a3b9402285271ac901161f39007033e266c6fd976d2a0a2aac02284df08ee265c2b383eb12b6392c7de8fc387825002022ccc91bf65db4555851108f20e1c4cb85671aca14cc0228fc30f7e3b5a7f7d29f028e508c0178027159d261e2cf819f1c1a0524a6a8eff1de2) (ReplayFast.packedGroup 6 0x1243ef95e3058e00fa03ecd67009206fc03c8ed30fbe0f1c551407b8e061c3c7eb403f97ee574c74a402f807e01ec66f9074801b0034017807d1af64a7c0a4814700fe009c06e805c80fb587401740459f6e2c3c8aa402f801a0f740228795001a00bc03e8095006a38342d687a5133a0aac0f09774812b0114006802f006a01f43d78795062e5dd4363899d1d9d01f60068045005e00d43ca858f0b0e54ec1518299062e0f6403e85ad0f4a0aac51d85f92cbe59dc50a921880fb0c5c3d7403581f2161cbc2402f87a6003601780351a7a580c0068035005e01141cc807d0b5a1ea4a8280c5079e1e947068f150fc63fb44ce8d47020a011c165856d1fd2025417595e105ce15f47f1823504ca1f7c6f040c5806a011403e95050b5a003401783b5079e3c5432280959fda04147f382cb15de3e5203ec7af006a01f4b59802f0736003402287950dea0f3c7068f150b061f8c7f68d470ace03146f0824b0882158c7f480950d8a27547f18fe5020b3f547b840959fd25acc70687e31e624dcc6f08d471fda3c54c0685b5020a3e3404a87df006e22c40ea8f50820b1e0c1cc837503da08dc29f8083106d0316b598e0d0fc6351c7f696e11fce03147ff837500b9031674c8fdf0b76071c7b8409d8fc65ab48e1407d8f5e003401780450f2a01f42c283cf013a1bac521971a813b00bc1e780450f2a00d4006807d0b0a02742c186c9073207a40629001301a57d42da84fb2f9e04143c1839b073204e42228ebd07ca14fa09cc39b03d64e0c1c48eb702721162062c045005e00d4006807d0f2a161404e81e9079e3c54364828507321c0c3358b69056e5af40629161020a37a46a39715053903160228795006a00bc006807d0b0a19ac381809d03d237a41e78d471e2a160c14294bf0ce21e04bec8eb7018a08cca78863d053b53cc07b8fed1fd23fac7c68fdd1e7a090c8bf423386ea18e413b41e9879e0e6c1cc983719d616d43c1852703d2400415f81eb2f9e0e220f5c7392bba07aa0f4c39b2dc1041606285a4813b1b24abc809d079e2f4474940959d3e1f6416382cb034e3daa03ec3cf1c19003601a8045001a54143d485ad005e0f3c48481211a1e161cbc6807d0ba65d9c76c9297012a3d147f18adb03d20b04ad3826524321f7c907407d805e0e6401a8045001a54143d287a30f5216b41e789090042161c2c783b51ab201f4082929703d347fc7598304820b026ca8d8eb71a961b3c22892c7302d01f608292b1137a18fa006c7af005e0e6c1cc83cf006a24240908127004201142c685870b1e5e343ca807d001a174cb3386c72d9e3afc3c183890a7e07a46a7400d806a2424010802f07360e6403e83cf0242049c022858d0b0e1e54364800d1d7e1e0c58683890a7e498c0f4c6393019003601a8909004200bc1cd839900fa0f3c0908127008a161c2c7879519d616d4a828b0d0f06159c6ac83890c461b9c14e800d012901f649e8ee2806b00bcb01803480f706fc0dd9062807f450484d81b721d500d61e783db200a4f4c07c402f808a1e5403d85ad03d200fca2b93450c6e00bc0809505113e0f543d187a508ee00d4b8694cf005610942f68ce72d7a1b2ca0940358202227c2d6810103be01c4a8293451c8e5514a2b87950bda0e0c78482b10e721d3424d80350d0201f47b08ddf0df6182a03ec2b323fa43bc0e2909c806b28eca24809d2e2d00be022807b007e18dc0f485ad0f2a01f42c283d50f461e940178cfd268a391caa294571ebe3c043bb8fb31fe610fc07b82330cfe1ddc7b28d87006a134cb9194cd04fa5d82119c48d08d500d67af8249006a011c16595e30e225002017c2b51e9a0ad49a28e4728ae0bf411995b1015600bc671423399ce0dfc1c18233302e1ce4a0c971c85fb0ad4340860d2a5a6182055c175024501f603d803f03d20f543d18cfd1db900fe0f4804500f616b43ca8637007e16140559505023e0f7c3d187a5077e0a1477282ad076a17ec2fc842d00fa4a7c0e1407d8bee17e433b8e4100020fcc39a8cad0076159c55582fd034a3e1ca00807d142a26ba17ec74b19d2157a08fc49909bd02ae022803f0b0a18dc0f4807b0f2a1e8c3d283df077e122c17e80ab124a1692055d29f077e047c0558147005e3d5a17ec04500f616b40f48637007e1e941ef83bf0916318414285850f2a34dc23487911ae20a6c1248cf50dee0b04c1683f504e2290c17e8d1712b61244401838d03121be415487870d6219847578d3a8df31e441248ce9293e1984bb0953f1a7234ea37bc98d0b5a1914154830515de2cfcc2f8b848c8b16b42b6448b8976550c77884df117a4ad40a4898d25f60c160a680af1f2a0f045c942b3836a52d4499411f81c25d5406f403f8c6e07a4022807b0b5a1e543ff936b0f461e941ef83bf050a047ca8283051dca0acc15683b508b630cc041807f252e109455c85672eda265c2048d011a2e256c245896f007e1bdc37c83c10312360c347448ba9e606944888932823f015c94f811f08ea3d5a182c7951dce3b94788411fa6d61e542cb8737023d07a6022807b0b5a1e54bc6858f0b0e0c149a28cdd084a1c5431b87a30f4a07a404d8f5683d34d147238843304e515c687978d03d2605c322821323d2122caae82ed19cd1916a2b83b519cd07a6c13934528ae343cbc6867f0d021bfc32281e90426)))) (q (q (ReplayFast.packedGroup 6 0xad204fc27504ee599c06780cd013e16cc03f800d0b2e1cfcb4a882a85c71e04be7836c84ef003413b82e3060a1eba171c27712e61ea42d9800d04ee160c1718edf0a6a16d2171c00d079e0ad617e92d884ef00fc00683b700ae067c2c683cf07a609dc3f687ae84ef015c77c8277033e163c453800d002a0cfc3d48e9318c20a0c050819b05fa19ba141c6f51b323c2c69082cb05d509de4c896bb034900fe35086a90d3200341db8275002a0ad428d8f1128625ffc041807f05060d4c1af962d1bf60b8c01f849d2cd21d3c31087a30102020c3d78f310cfa18d413b42e38d5208cc3d196d085070b8c13a82b5286201fc35086a90d325acc28d800d076e00541f383e52d2a1aac35086a90d320cb476f837d06da0b9c14143e7ad660172171c2b50d421aa434c96bd001a0edc00a819b0cde1e8c17e42b5801a0ad4171839bac5a22621c7c6a10d521a6475342e3801a0edc15a82e3001a0c1601f87ec85c71a8434c800d002a015c3d1896a856b003400a86a9056a0b8c1a9803f0e9e0bf63c185b485d709241819385071d0ace0b682b285c700341db82b527a61a8434c8275067e1ebc37a898d079e0f4c6b8879104920bac05182e31d1e0b1c17e830310062044b528991034a07a629381e885fb038c06e42eb856a167c00683b7056a4f4c1e98b650f220f3c6b882490f5e1bd435086a90d320cfc2c182eb1dbe14d40f481a506fa4aec73d8813100a0c0a175c2b5001a0edc9e9805c856b0ad4166c0572c5a359215ac6a10d521a6400683b704ea541c0cd8121079e3a1c6e84275877a00320e9cc171819055605285b4807f160c2cf400d801a074c3a586a5075a074c13a803f0d4a1d2c00693312d661cf434d874b0bf217f41ac982925fe055213ac3b90019074e0e982b483db1c9c9c941d3807e00341dc848f03da003419a83cf1ca200fc03d931104ea01fcb4a8411073e0f4c3cb95050f4a4bfc04082372556074c1dc86992ffe1274ae987a907aa52542518f21059a18743b442cd801a5254323859f0b5a0b340ea8a7f15de2cfc17a86de859b05340578a83268e3e520f6c03f001a0ee4247800d03a601ec0f642c3810e021433f41d383a60ad603d85710019074e03d803f001a1e5ca8283b9056a10441ea87a9079e1e943d183d31e220b0c728929f059a020403f82132d2a02040418fa9262249e40e996cf034a0bac307868085d75db412489970ace266c4858d8b126e301c7f281b50f0e3f22166c00d007e01ec1dc943126210b0e006803f077201ec26042b5801a0ee403d803f098208ce2d989ab0b6901ee006803f00f64c6c3e4407b807e0034a82931b00f61ebcb998232853b309c37d87ca846700fc04d85d300fe374409094ad03d716b40ce407b807e003498d97670ba654ecb33809b0f5201ec363931b0d3a49dc1ef872312925724037808101060cd425496cf1d7e237c3c188bf0c1e19f4119935d29e101ee01f800d2636599ca8287a90dea174c03f92bf01025d9ca9d856707560f3c2da85b305561e0c2c3858f25665aec2998d8700f61b440d2829d03aa3ad48ee8ba7198a3cac7aa91711fa63dbc7bd878703d50a760a696eb12f500fe14e874b007e00343529330853b00fc0068571056a4a7c14e800d0f5e0f3c72842b5807e00341618570842f261415a8d4525fa085a161c3d5053a00fc00680f90f5e0f4c1e787911ae2263407c83b926ce4c441cf82812ba6038416181c1037639dc0d68f2485873c9c83c81c705963ab485e828d068a29aa14ec7a9001a00fc14e8570857f10fc9d342b382c605c483f42b199fe372c83842ab866a1e0c1ff429d853a4a7c01f800d08220f3c9b38b9502710a7601f800d07aa015c0f6c5b30b6a160c20883cf26220cd44bb8c2f09f61e0c14083ff006614cc3b484070b4907ae39693d9078e26fa0f4ce8d0ae90786b268da282ab3e3c1c140a98152163c0ce403f801a00fc3a586a5075a5ccc1ea961d020b57ec6d9403fae6600fc08281551086515c00695c90f5e0f6c8e081e124ee0e7c72881e9014e3eac66e81211aa206720f4c39f1ca208dc66e8533302d078600687af23820f6cae481e882ab04141ee8105007e00340f0926d001a0f6ca2b95c924ee0cd409c80a71e6233740908535033a0e040aa876083d3515cb5d813883c3003401f810507b65724a2b934511aa55b45ea813986fe573411b41059f4e00fe1ea961d2e6600fa062c7130df63b2a04ac8010df63b2c75581bf0f9501f66e48b450fea309c0d68e82807f01f401f800d07721ebc1e983cf0f4a031404a8e7d299102566308da91b323be4124800d1e160eac69082ed008e0b2c04a81a51f2a3c74082843f09860f9a082c0471e3a10fc16181c11da503166cc800d1e165c2c1d5956d1a420bb41658f952a862aec10981d51d2902562a28f0b1a4237440e096bb22e501f601f800d0b0e16342c783d3079e1ebc3d185ad0f4a39147eb961d001a01f49f7807f295a394203ec07d1b5236647858d212bc20b2c2b687691f2a1b2c2658f1c80fb137c3658768807f3bfcb0e800d2e663c2c37a83ab0f2e163c1e983cf0f523a4c03d8d9918c23be46d48da5007e069403e8f1d0f0e16ec805894d078e1cb203ec14d0f0e3c7201fc5871b4a36646d482cd18c2003478583b92d762a9c03e81d500f22a9c2208ef91ace) (q (ReplayFast.packedGroup 6 0x1672098c017000e1a6c349813103d23a34b3441e9800e005c09886f505c61a6c34981e90e4607ec28683cf091a0af43f197330aea1234286800107e61a943a585f71eb60cfc1af86350916126c56087d50376390c71f87871c0d0af61e786930d361c8c37a800100760fcc35186a50e6a0a141de929f195a003c6b48b23274e37cc0df8d6083d3001c00b80bd079e07a458896b3091d07a639e874b077a2cca098c2e30bee17e433b96051b76390c0df8d75253e0edc9e981bb1b29005e15e80170306001c34d869302623a340f493e50e4507a6a2b865c826304c415e8017000e17dc2fc8677093200246a68101199904c61ea801680131d2c2fb85fd0012086200bc42507be001c15e842505d22174720869b0d2606143eb849d1d1a1c8c0f480171bb2003c37a80010076368c6f7863727ee4d6c3d48130893b591424cc74b06de003423bd6051c69109615e873d0e960f3c21296bb0705109600382bd05d20f3c171842503d25822174c2bd08ae197412a80070bf217dc33b81e92d7e540a15ec47705d20af4003800107e61a6c351874b0d261694a2c83db113a0dac00684d30e461ea438f85b488ef0af41ef8007057a0ba4b99899d0b4a1a6c34984770e46135426c4477ae661096b028dbb1b2a06ec72142e9857a001c212874b0bee17e41ed836b001a585c1eb965f13c227ac17489e4884b02f415e80072e6626745cf83d685d315ec4f342bd857a001cb9982e90eb61cf4352874b079e4cc40d383198d4a1d2c349862c85d30b8c1eb869b0d261c8cb0283d52c8e36ea15ec0070b3e161c1ea82e307ae02f41e78319093a2e2462040078bba176400342b58bee17e45df82b48013157c1b540078bc20af4b1685c70012001c0f08c431cea1eb4b0242bd88ee001c00482bd05d2310c53c869b0bee1a4c39183bb14ca1092174c5c71566126215ec2e9057911de2e38009000e310c53c81e10d361a4c39196051ce91096559800107e617dc2fc8b4b0cd638d45b38bfa80130024b16842485d35924b044009800e1cf43a4874b0bee17f439a842506b226742e386830b4611e400482f329b60dbc1ec965f0f5a1912004c359133a130400083f30d361d2c34987350a360ba41b58c430e4632b4b028e6d1b76355c0048d9485d30dd41ac869b0d4a0ba46f48d90884b001c2e38db72a0a33c215ac5f70bf22f02141c0010bee011c6938d1913263452003c0071566171c39e869b0d461d24352874b0bf217f42fd85a30b3211dc14188f9079e0f4c17682b52b52109c044959e856b048439e874b056a2a542124007800e58b414144998e921cf43a5873516e1001e1e985c70b720f3c1418c432a0a0d6439e874b000e069e310824f0701001e28d86a50e960db42458f5b050a12640238007034e34646868d150fce344224cc4a90982000401d87bd0fd612640ee849c8afb15f46f746718d4a17dc34982b90dba24b2335c0011b8a180471a46458bf2279caff8ae113d118f62e68e6e827b091409e4639800200ec6d98d5b1c2118de0b381611a6518d600083f30bee013452988708c5b0db465b462982ce4e2a312c4770b3d185e0b386168c4300041f9873d0e921d0c2fb85fd0e6a2ecc659461782da34fa248c3690921182eb9a8a4c8b2f165c6cf82491b35165eb3f962d036e165a2f6c23f047a37aa2b1d67f036e165c47d80990372158a2cbcd6b0b7635b2004c507001112763a5836d093a57f21aac00107e61cf43a487430bee1cd412c8355196515f600085f719f637144af8e348aeb04dc6cd80ef19dd158e6898d250b76349a2afc00107e61a4c2fe825928e1146e09b8dab01ee366a286c6170001134e7138e351142350a245c48b0c52090c6e044cb80020fcc351966f1a9512362468b6d1b5d1306000843908763972254d6752ca9002e21c800a893b00041f98bc28937000401d87bb102a0e546f5862d274d12666db963d1aa9124694f9608891f00041f989d888d71d2439e83590a7a590caf8950508d6306a0d3cd111a26069c686448d82e205bc6cf448b8c5237aa23bc6a30bfa17ec0cc88ce88d730746974425917a0efa1f2c2e3084a0b8c182800d002a58b41f28d8888d304844844459829a02bc58e4445804201c40a1442985c615c2212c7950b3e38b2203d2d9123e0dfc3c0984287d7067ca8c92dc87cf18944a843cba5d60172182c2e3001a0c1418b830f04132d341cb86c5002a2d3448f882b06fe1e04104430585c610a400642fd872e247a171c3d5007d05560aa83592c5a33220f4c69b0d2607a20aad62d0209027603a80730cb900fe006809d0f5e0f3c0aa803f076e0ad42d6819f05c50a0e39e83ea813b00fc1e7800d077a1d2c0aa83cb013a2a84764409d85fa0554293803f0f5216cc1e7800d076e0ef419f8283013a58b4234428386b24f4c47c8b652c5a06941418ef885fb1ea42da42e3ac5a22ea15ad739077a1cf43a585f71ae5055601f873d02a909de19692d905c60dfa13ac7831dbe14bc96c403f87aa00fa119ca550cfd0556415800c807f003401f839b02aa16ca04fc70730b500fe04f800d007e22643f681572d2900fe01f8275013e00343c982330f4a0f3c61986ad0d960cb4495850c8467027c13a8277001a033c03f8c291131027e0068397013e167c0aac1550019027e04f8233001a09dc1db89090242) (ReplayFast.packedGroup 6 0x614464941558002001c00485f90bee04f422c961b1b66399c0fd8e5507c201340b78137087a00ec15a87211bfe092c03688071036100c0aa8511296e192c20e4155827a001c00485f90bee1164b0d8e6703f63134654854d02aa28ca098c007001217e42fb84592c3636cc73381fb1caa01340b78137000210f401d873d0e9204c40828b671d221c84283820b0a7e37fc6a9824704964a7c6e9833f0343592431c413d827a001c739413d800e00041f9813d02fb02f4250413d817a0024003961b128217e42fb85fb1b66399c72f813702de04f4b93844b267a144418996bf1bce17b43df413d800e0004004814d015e36cc23e8d070e7a1d2409e8c4b0a7e0d6451c8d8c827b00240a680af000e000423e8d0719520d649b584f518ad02765f6809d00aa014c02880070bf239cc6f38e5519520f9a098c5f90bee2d9c5fd8c4518010026003863d001104162fb85f917b100263d680088113001c664951b0209002600485d1000e39ba004c017000e17e42fb86771ce600041f984a1107658b409885fb084e0024041808701120f4c26586210ce104c600385f90bee19dc739873d0e9214fc6548c90802f17e42fb8677000e00047338e731aa6141c15a40099c56001e004800707b64dfa004c0070262002404e805500a21cf43a485f70bf214742b795f112ba253c4a8864b1ce9002600b8007003e0024abc813c802f001c2fb85f910fe21cc43a80170ea61dbc32585450f1104f6098800700e201bc03980750d4a1d2c1718d81075a068200bcbed013a015402885f70bf221ac43f887310ea192c28740098262001c04e80750d361d2c34980092cd2005c00682e306d607a4391849c802f013c02a809d0bee17e443f887310ea005c43340098262001c04e8071004201cc34d869317da0024391817d027a05143a585f70bfa0c5c1ec87a0827b001c0988bed0d261a6c04e80090e4605f42fb85fd092204f20bec07100e601d400083f30bf20b8c61d886b10ea21bc433867910c500260038bed026201c4037804f00a201cc03a86a5001205f4006942911fe06862c381a282fb001c2fc886b10fe21d47e2886e82631774003804f00aa171c3a4873d0a3a027402885f70bf21764af8895d129e254448c80178c96307a004cbed013a015402885f70bf2255c4c789a1188a143a003c009002e001c12d83d90c9900260048007034205ec9f2813102f906860d080171c6106860d08009002e001c39e869b0bee1a4c2fe825b0e4632f41e7848d034e0d7c598821904ba390415e41a78012001c349869b0342005c12d8723197a0f3c24681310aea167c37a86a30e9216641808001007639d46ea8e131cd60a0c3c3824683430784098c00700121d2400b95ef0255002609883dd03421a9434981a7057600240d381e1817a05f20d3c017000e1cf434d869305d207fc09881010342005c00387490d4a1d2c1ed836b2c2e5b6409541a187aa04c615b81a703c2001c00b813103421d2c2fb8319191a0dacb2f866b13c90c661ec8130834300041f9873d0e9217e44aa81a10626590c559844b029a02bc63189410a722d6c625841718210ade09885f70bfa536c0d38c710e960dbc2fc82b72a7626741ec965f13ca279c3c789ea856f001c00b8131062e096a0d3c3d302631a943498131034e0adc15d8009801215f215bc131002e001c39e869b0d260ba40ffc72303fd069e098873d0e960adc1aa81a6856f1a4c34d8131000e005c12d872305d21a943a582b9079e0db418c86251eb5096e39e869b03ff1e9c3d74131817a04c40becab3000e1692098c0bd002e001c3a485f70bf204c412d867d08ae112c235812a826304c42e18017000e1cf43a486a50e961cd4b6c86830b3d04c605e8007091e0f3c00b80070e7a1d243a58e010255005e00b8131020e22740ff4131884a005c15b817d02621c8423b4425802e001c0be86a50e9617dc2fe800d084a0da4a6d8d81075a4f4a15bc2b702fa005c00385f70bfa10942458491a9b6123a245c74b092110961ec8016856f0adc003801702fa07a4179874b0e420f641b58c8d2cbe1912174c0070eb50ade003801702fa04c409e83d9191904f600083f3273a07a43a585f70bf20dbc1ec965f10b6278c4f589e513ce2d7c325857b026e185c6ab8dd7027a38520f4c74b0bee17f400681e129b60dba0bec3d3002d04c66388017802e1cf4098817b02fa042444e83db109905f60be80170262001c34d869303d21c8c3d783db056e05ec39e86a315661684c2a973910990ade09883db02022274b04417d82fa005c09885f707b61a943a5817b0e7a1a4c2fe82b70576156c1b48ab8856f0f6c0bd873d02022274426417d87aa04c600b80070d361a4c098856d2cd2167c2d68e8d0f5d04c609883df02fa04c400b86a50d26592415b8da305d21f8c2be42e9800e1a6c349872305d107a600395ef03d10ba671a96590fb505f60988017000e1d2c2fb85fd017a130428d817d091a0ba4212855b0921109624685f90bee19dc32380071a9a2da4af781f104b6182c2cb85f70bf219f422582850a36130433b86f5000200ec2b1965b1b350ba62fc85f70cee1bd4000803b0e9617f400683690ab6096c142867d089637bc70f804d274e0924702417d817a001c24785f70bf25afc09886a501061a4c00b9649056e05f464a41e99566))) (q (ReplayFast.packedGroup 6 0x68e3d581a2848f55341528464834700042d181e1014a168c0f085a7048e0a6c1b784f70f0656a429e844b02b2055c0d183df1bc60c3459284608537168c1e783d30632000427b87950f060c5429e873906f6032c6f2847b01420b9c14d42478b4607842d3824706de13dc3c195a90a7a05640d1831507c2032a0d1c00108961e54a0195232e3e18c43048c2503450aee3b493db0ced091e12385a303c2169c1e783d3074e0efc00084f70c8e1e543c183152b5214f439c837b01963794225815708f6029c0508df705ce1abc3668193912e1bf415d84b916362c9c56f819315d90e9e2d185a706310d666058f9b188d091e2d181e10b4e13dc1ac83a7048e0f863c1853d08d225920d1c0f903465ffa1d3c5a30b4e0dbe27b88ed2526065c2c595c900660fc422588dd06c7500c9b183de86b3168c0f085a7079e0f4c1ac85a300020efc27b86470f2a1e0c18a95a90a7a1ce41bd80cb1bca112c0ab847b014e02841738df70d5e1b545dd97310c0e2e3425f8b8086b3169c1e7831991ea0ea418ac78307023abcad441e18c8e07843d581a104be1b540e6879a84bf06d451892d1147907363b681cc83c3171c3d581e1034e07841e783d3076e0ef412f96671a0a599cbc685a30b121e540008c61034a0cfc1968edf14aa248c13297270cfe021c21793ef281e2e1c13bcefb2bc63de212fc1e92a0a3a020fdc15b04ed07862d181e10b12162c0fd825f06aa259212fc31507be097c18c4355adba11a47314319832e4c84ae4926d027226940ad4315a526065cae4833500660fc4757844b10aa1e04a0141fb83c20f3c1e981fa8603253409a8b52857b2f8460c930b150d0ade679900c85372c940be425d856e4d1c55b8a8725a22a4a12dc3c7053507ee0d285a30b16191c3ca825d2f1a343c1df825b1a0a31840be8301057a0a1432386b3062a0b04b8782710cee09945db972714765d949f795412d9610bc77d8f4103f50c5644b86fd05760f0415bc2b715f50c061e28301036a0c4e3938b8a86030f1432382e92e1e09944fc9765043a2122174c6d5078a0f1cb758ad285772e3c25f8b8284bb162c2c486470772599c12e93fb02fa0ad415d82bd836a327c9688c7a8577225caa08edb056e0b2c9a38e85301e2ada15bcb2725a22c0a15ac3c7050606d43938ae885375bac3cd877516010a0e61a8c87160109760cc82f104ca5d94757822f07e2233a12dc0012a3611a47728f2d06fd07860f0824781f207feb6e81e883c30f3c0f041fb849250020f0c5a311ea0efc0f0847503d24f04070986704c907a60f483a721a6071c7bf41e9874e454a0f0c0010f2a166439b874d0e7e13fc0988383152a5b9404397a50cfe5124319829a834f0e5c6c441a380021e542cc86970d5611cc23a8f09062a23a477086110e9d06865348a4125a228d2005cefd207247e48fe800b23f506160008c2e82fb3ae4786416f8daa1b8451041558f563d6209fc04f1e8504f60c38f4a826f3ca49aa40618e7e0182007c249001d04c639f840c820b05c479b40d5ad8a357205ed5e111c5027628e8a088113112c336406189fe236200bc3d91171003e1c587cc801337f47064007848a2482000c00100120a7c0444001800e022400083f30d461a4c0078d9728b2027400b95692c6604fc64a83bd1c55005e0038e7300020fcc6cb84a108f2399c04486a30d2617e42fd8d53002e141c0b58d4f1caa1c840aa806101325c8a04ec00107e6001c0be400f800e399c0048089000200ec04e8e73017a58ccb16833f001e35bc0248823026102f60038e730002399c21d80890076354c00b850702d6041405e8d0708fa397c084872107b637fc06a8cbf01de250c5198a85296e353428882e304ba227caf840bd800e39cc73380011aa6141c082816b002e10ec044803b190a5b749b58d2b008e02f439083db1bfe018465f824b18ba13d4a5b40bd8112533c34d869306c50276003800901121cf404e8d53172e58ca04ec007013a341c000813708fa02f472f4137800e399c00085070b86022439e874917ae280c7488e2b05c6227c29e409d8bf217dc04e867682630f6c708409d800e5b7469580471cce02244838d5302d60004a67828508761bd401d8e2b1aee0ab46ff8061128e374a044c08900e201d40048577013902260038db3026e04c4004800107e615b4b67945d0a2202240c2808b08a6128400485f90bee001ca2e86031ce611647378e5f000205bc09e8a0b07fa12f450e41858002001c3018e73087a00ec0ae817f030a05e46a98e111ade044412684f282df001c0b7813d1cdd05be00085f70346284209ec009034d02260038131001251743018e731b6604dc00083f30bf217ec15a808908f2128449e84d502ba06142138e111caa093441e408982620224004800728ba180c739813d034e39ba044c00702620024a2e86031ce617e42fb8001087a5b3c1f9873d0e921d0c39a8c7518de26e43278cb3067e250c0038db3026e28cc0d08088827b17dc2fc962082630004003813108f200242fc85f7027a1164b0d8db31cce04dc0b78e6f03f639540aa85470a0e082c6a981a72c5a1c7c51f41a7800e0b8c7154155800e000415a883d0e42092c6ff4131827a055409841a387fa296a0aac007001217e42fb813d08b2586c73381fb00021cf43a481550a8e141c10583fd1aa6) (q (ReplayFast.packedGroup 6 0x30d400080a51dd1005e00787ab002e06d4533876d003749fc5104017801e168c3d5800b0b72171c00b8a6913da539c00d84f70f0614f4ad480cf2a7a02fc4ee985f13fd033e534892914c61b4c26b40bf800229a447a8c2f03320a9449481d114c5006e51a8881110a29a40d08a410cc61dc4276854b09e20d0c72d8bff1b59005e2d1800b001e171c61a86d5190e28fc27b87830a7a56a400b89fd078a4cec51140178002104c3c184f711ea0cd493c81990ed20a9415d8a6107021dccbe8400f8016168c00b87ab001e171c000825b067e274405281a7065a0e5c1e983bd06da06940678c6103e2341400d80bf18123e6455a40bf878a05f200dc8eb04ed003e3d58017001616e42e381b50b46064c007810d0b1225940da810d030e34144e883cf07a60efc0d28c61050a068c3c1853d0242066c05081e116e625844db8bc530be06bc05f81c106b2006a0f0c17d078a0c4a0d1c1a51a0a06d40d1817d078e0f144758ba117320d6418592d0834706d464f8b7309c231ea086c0f9055219841e787871ae1003e2d189d1036a064c68288f5066a065c98d85890b1606644b28f1b079e0f4c0d28efb18c2003c08681a30f0656a41c082a52ba607845b98c091eda2ad20f0d36d133e07b20d1c1b502b6021c03f81a3193e258463d854b20ad068e0be82b527de54f4173822f085629ea086cefb034a043415b800306fe1e1cb4d95d3068a469a0c9c9d10f2a5b7414d81e90b1211a4bc682bd194a546cb33835515b62d8c400953d0ace020c14283cf055a092c21394f30fe104367658eab037e45f200bc001002e168c00585c70f56078427b8783014a14f4ad4815902ae104c0fd81a3030e11a40cd80c5014230dc1f083cf07a60efc086834b050a1acc119953d0842022c1168263041a064c32d8b1b07822ef2119c1a51a0a27441b183190db22af414e41a3800213dc0d1859908e63c24157975c83f70004052878311ea0cd4617931b03321da415282bb07020874ae9861d0d3249dc1e98e0b129a5d445b7813518ed07864e885a30f2a097411981e1067e069c196839707a606941b681f1019e34140d1858914aa07ec18c829d98c209da0fdcc0b178e3e6455b40cf865a0e5c1b681fb019d07861df81e1058508ce11983bd034d08ce14289d10b461e54161858905f20b04a9e8307053a08cc63083cf06960d8e0d28d050d660c641ac8ef32b720c2c63b43599cb250021a5c94d1c150a76b6e846916c62fd414e86fb1ce10be615e80c505c20be41e08b2d174a13845ce42f9958e2c0c2708afa85c32c9c1e08bc6857b5e3404d835508d22424a8d88e9079e0ffc1bf808113ad09764e885a30f2a0e742bc88f526360a6c0c385891a0a031418a825d058254f493683c9079e0f4c40c81a518c20be212ec00126360cd412e82e10f021d3c3b482bb057a0f4c64442f9862a0ba418c87bd22ee0be474d431980965d444d442e985d22a1a18ac94d1816529c55b42bd84ba0d6415e830b0df63c6a185c7051dda141c3c3902085d32a4c2708a7685c309741708651180a2ac4a448b2085c32c9c6059489156d08ce74e823319d90b0e0ff81a2808336fc020425b876e0cbc33d836b04b250f4a1495c90d3251c200bc5a30016171c12d84f70f0656a429e8413002e54f416182e1078a27e41e28773108a49fc5c642c3aa7a104c3c18335263649b41e78381043a1b5458296eb180630fc9858aae802f168c27b87830a7a56a4161801685c30314b6e846903d1005e00080a509ee1e0c29e81592b52104c36a879517760b844fc8423055e1664234819b27f6005c1df83e0802f00042108157002e0434b698eb7045a098c10681f10ed214dc19080c5078e24ec1a58aca85c31dcc422949915a50b0e0008413014a1e0c47a8335185e0a6c0cc8769018a0a9415d8381043a0f1c36a8b052dd62c7a15dd31b079e0e6493b95c904261a6430e42af8d3e11d44698640854b0cd40ac87830846234c46e8381079e572212dc9d104b60e5c0d281a7077a1acc196839706da0f4c2bc833f190e0a94a9e81fb1a0a031463083c513f210544728ba32b72578cbe142a5834e0ef41cb82e9019e03120fdd6dd019a0c2caf08ec0819f03340678027010201fc0fd425b84b61b545dd8c87186a2e8a0d1c0f91a6e19841e981a284b7030c2d188f50b12162c98d88f5032e06640c386d5054a056c03f8c8704b654f493683d32eca087411788cf07e2104c5828a8d169e2f94a518c4e854b0cd436a825b24da0ffc3b593008537119c47a40c588c237241e980c484671bec6e341e192ca329470441a38df61e42005c00b0b8e168c3ca81a303ba1624a928085010e08ca0eed62d199506a6879959103523c120d1d62d0292051cb0e807f005a009c42993c1002102ee4fe83c313b5002e3d581a30b4607842d385b90176168c27b81dd0536112c75787830a7a04841b784690336029c1b1863105c2002c50989ff13ba0f04948400b82de3b0c3ce876d0015077600084f70b3211d423986ab0f2a1e0c27d80cb0f0a56a401982bb0c22112c3b184268177168c0f085a7034616e41e783d3074e0a9400084f70536112c757978d034a029418a837f077e37944748157050a318404680a701420b9c6fb82af11064ec40ee87e90f8a02ec4c042a589ee032c18a429b8a7214ec3bf82c3281d) (ReplayFast.packedGroup 6 0xfc2bc8b9286c30d8457983c70dc657940a6436186c231a401f8b9305e2318c3b9927f18210d861b0848314550d8601f9461172500fe1fa8c65007e31a4168c3c5018500fe168836116861df43c98015072e2264000830b2e72362401f8a2a85a31df41fa8c6506c22d0cbc48af30782497c589821d1982224c1688a8287eb0fd4b77436186c231a41fac3c509390d86c2f8af307ea1ea463284a115060d8451544a185522f5c2508c1087eb0c8c62b819530be0e949398af304d231a454187a9029a0fd4c338f8518c912860a684bf0dae342cc2f865115e6318c378877900b5127699d8c10893705340578c11029a15e4006849b0e4e238224dc14d015e126caa68c4b2b4a318a24dc14d015e24e43bd868518221b5c98d8a8307ae0034aa6946d18c6334c7ca44998d6a5eaa247c6d31f01122e3d5848a8347122c0d187ab17d5068e24781a317cd124636a8bba891f1eb4245448d800617aa245cbe3140a07545f494c317a50d86191826906c1120e006978888f70ef41cdc39b034d11de0968d8888d70f041e389fe88cf4c1c2df81b7269507360e68a410ee229a2230c26d14bd00666af801888b317140014451a1e642840db9148884b0a749e2937487870f0c9ee8725260910865c88af130be2d0220ac195064614043469484881b1b6464d43fdaa7a29121f3c6b50d86272a1f2c3970001000e2ee800287c35e3403e400b89ee136c3c195a90a7a109c0ab800a84eb28fc9408a228003000413a409f8002027a03dc00100f5086e000821a87a30004c08438f80020e3a1e4c00107c90eee00093f8874f00047914395800226221c3c0011d9d0dbe0008f1086c70004749435980023b7a1aac00118490d4600096e4869f0004bff434b8002294218cc00106a10c560008ad6861700044d343018002184a148c00105210be6000834e85ef000458a429780020a5a162c001058904ee000813a814b00040524077800201da174c0010f090b6e00082f6858700049a742bd8002610215dc0012a0d0ad6000983285530004c1642a580024aca14ec0012e310a6e0008894852b0004b5e428b800219ba13bc0012da1098e000927884bf0004ac0425d8002559a12dc001290d08ce00087ec845b0004a6b420d80020e1a0ffc00125c907ee00086ac83db00043a741e18d665cc20d4c18b2bd9002e33984dc8007000c00581a90f56166c52587ad149230d452341a98f56078400581a903da13bcc23942513f907b60f681a9946a28cc3d681a883c31eb400581e109de07b4a1694250ee629849ad82f113a507b685f8a2483c328d40d9ca33035330d4518400b8f56002a0d0cf21107231fa0c6c75303c104d60d68e88817f0564462400b817e002c001859b0b8e1eb4b9081a1033e1e0c9ad936d031a04d411a986703d22c4c1df950503510686b90935b26da04d4178818d960e30d45844135831a4c0465840bf8006002c2cd85c70f5a06cc65c8c2d1976317c0d080bf16b204d43c18b3103da2eb40cf97f51fed07b636b931b066a2a6c0f08cb505e22c2c06b934705ea099c32382d31c1608741ec838083c32bf4ba840bf8dae02fa0d9c18b28fa57b460c40bf997625b44b48579175a12e410f87832ff22c4a005c0030b361eb40059721036602fc0da400b8016317c6418cbb1972152c3b8889b09c24b44ac283f316b2191ca398cae836730d46438c8083431d4c3ae8c7c8017062ca3e930718a9000e3d580030b465bcc0d980030016168c0d087ad039a07460b7879a83435bcc0d08a410367169c0e841a1946a0fcc44d8a6883274d9c4e9400b8f56002a0a4c0010325002e3d6800a80fb00ac018847310a5002e001800b0b8e06842d196f300fa06d40d981d1036a07fc1f9814883675bcc1f9978d0812020c043951b029214eca0795a8829307840a4407d8b4601f40d941d18f0656a203ed6f32f1a1024041808708a2546c9f7896507a601f404ac121281e56a40ad407d812a01f20d9c1e92dba3a020d7c56516690686b168ccb2f1a54940438408829331ec44d8c9e8017000400183f30b465bcc2e388f5001605240da81a1032606d43b68335053605f43cd87270db630f444482b48343000463d889b0326327a0a4c0012de605240c981870af2321c98d81a1034730d45f441a1986a314c5a894a31521052600096f30292064e1b28c2e82930fcc2bc8149166e302c5f584e117c105260c3883126360c5417480b912260a2c24181b32f0e1bec1808c18801758b40059525076e518403f94091cc504360e0909280071eb400140cf878a0f1c56940bf8eda526458394a526da0f1465882f1175102de98d8ab6802f2d84806400fa5d6000407e82da801758b40a481472c3a01fc01380dd0021000e000800f0b8e168c00180a509c9000e005800f0b8e58b4665962d13a2046ca92961d077601fc0ae833f2a36005cb7c8b63186e093400180b7121e5a6a05bc39510264d5c49f83d112b1005e0509572801f000400589d10b46003c00b833f017e21dc0da8879141e28c435f825b13f602940d3832d072e097c51e83bd034a0db4bb789cb03e20934b4d8269016e0a5205fc001002e005419f800f0b461eac00589d10d6602fc5348a13110a220451a979d14ba512c30f89cf03e2096c4ff80a5072e09a40d08a41034a1fcc331969b2edd02fe00780170b46))))) (q (q (q (ReplayFast.packedGroup 6 0x1eac05d959d078502ee3d6801b01761e5c28085450b7229a45338881110a284c359875114c61dfc03b8a25097e20c4bd5935308ba12141fb866301de178c2e685e709ba45b4314905080371eb405d83e70b4e05bc280856b0ad215143b6801b0eda1d5c3c4865109ce49fc50f44e78eae1db43c486470efe260c4e9807528421bbcabb8405084627040cb803287cf0f9c0b7872714310f9e280949702df02ec19a935b26da274cc2e8a6081770f9c0b7850d30ce274c27389fd144602ec7878093014a4a0c52444e787ce1db40b7850d30ce52644e943e782de1434c3389d30f5614044ff83c3014a617c4f643c387ce28920b7c7ab0a020f0c0b78a25142656741f3d0bf149505be28687ad078614040b785690ad60f9c4e993a9217e143c4f743e780ea4984c2e97610a3e108c39c874704fa0ba20b7c16f2dd6288a1e1c7ad0a1a1eac1f383c3144228944e189f10daa293c27343c38f5a0f9c28687ab0786299c4e797ab0912145a1e1c45d0f5a0f9c2868727036a27f4bd583c30a2f191ca9e89d28a1b1eb42868a610f5629a43b981b50da627f43d58bf114d114362868a5f13f61eac53383c5265d14362a2850d0ea227e2287d59d13e9143628687ab14c61b543b68bf08a1b15143a845018a021eac51a450194661404af388b28a0315143d68a3114661db41e383c513a627cc1788a2f0ca23b32131ce69225e03bc76a406582420cd4131806500c2056c03f9408812b025420244f381723002273c23113a5138e2e384dd8bba17842ec848c85b7005419682da896715b4758433b8f5602ba00bc01706750ad600b82b48463005c11843f5802e0fd2246c0170919116600b845887c3005c1f0400b802e002a001c0170005032e00b80ca80fb005c03e4333802e0cca250c017116904de00b8136893b005c75b40bd802e02f21a5c0170695119e00b875880cb005c032427f802e09fa222c017101d102e00b88da83c7005c0f142e9802e0ba2202c01711e90fe600b85588713005c4744361802e21f2058c01701610c3600b88de80c3005c0304305802e233a179c0172d61087e00b88cc83bf005c465419b802e23220a2c01726b1034e00b88c08117005c45f4075802e0c32038c017115901be00b88aa80ab005c4544033802e00ca029c0170115014614583ea809f323c8ed4025893a47ca011d2270b76488a010c54d0ee2119a00fc6d7043d005e038806f003e077c00b804f00a201749d685870a01007e00b85c70a02175400bc06f00ea005c00f84e700e20bcc0ef8360803f008c03a801700de138c012805311ee007c17980c901a600840278051027a12cc02a906f1d52066c05c931b112101560698055009e07248d6405381a601540278051080a128428b8fc1039212ca012c075002e01bc01184e300aa0144069853b009e23f448c8957094212fc26e8fc680470144027801f0042008c0ce802500a601ce8378f6903923cfa029c2f3031606244734025803e0084011819d00de0bcc0388051009e0044010801f2bb64a342f08145254a25f2011d3df0e9a1cfcadd8021003e066c2cd830500de1cdc222846f002e008c012807300ea014c33f85e907aa0f6ca1e83f906d614a2029c01700aa014c028807300ea0e24321430580a2013c67b40d38e520c1403a807101a656742b940d380e201bc010801f009e01440ce80d300210c16038806f00aa013c182840b03be17942ed876511ed0c16182840b803e01bc2864305803e01bc0648071004a01d40ef85e50bb6102471140178f5a01c403781df09e64eb418284f305e6013c0288cf70a1e005ca9b83618816247448b81d528560d8448c450f80de007c2cd850d8192005e22282f3009e01445ae8017035a56fa182c7ad05e601441824501809e01446e844f5a2ea3c7c82b44f3809e014402e44f18eda565a259c05500a2487c8558517244d102e02780511d1612cc20544e58cae194c0da44dd8392432226dc3c526751366365980486c316e403880750aee0d82179c2f3110e136443d86d52dd621fa26cc05500a6136c26c887489b70bcc9b6888689b31b9ca7842f385e61ea443d42f390fe1bfc43a86d300a6013c26c885705ce0bcc7c044d980e601d426c886100e201bc029804f00a222644bb885907b20f3c31d8f0e89b30cd43be93828677049c19d819a856b005446881ec8297082c78c40b38c2a07b2049c09314ea052c26d409381262d5c99a84d902962cac0498b570166137415a935108b6061c2bf44dd958a024c5ab841b1679136626c84e50299136604985b913d6167c26e414b81264be45ab409393d613645ba84e513d605340ea800d1692024c2df8b510a8a13dc3bd92df0a7a061c0a581cb309a4d0c56244e593d613649a444dd829a00341ea88a489b74c6c59544d9a67250fc59544d7984e340c66b440f81f6103a26ac5ad1b09134eadb83b7001908c63c19319046a4984377823104fa108c47888e902b252ba1c4c3890f0219fa265c43f02e21eea262c35b2ba50de61bc8076898311544b844bdadba096cb59432986525c8a254d52100625592250c4c51ea512762dd91f481cb03b40728f7e89374dc42c940af829a02bc01f448388a654a222cc5c908b10fd600a88df28510d8602893bc807f0d84634803f172628ac1fa848318ca0034adb4483945600fc24d8b9287eb) (ReplayFast.packedGroup 6 0x185494f8dc31a820d140d7820281670df41bd8ce50e6e0494059809101cf387422583ec81670df467280b31c4203d41858da08167095422a88d51b4203b40738cf91a360b746f4409180be389421a804d00d20dd4701805919ca17d42f780891c320c0448f8dc3253e00e46a087b9068a329a044c05f1c4a10d402680590be617c42f7803b2d0a01b4409880710361074201854b0a0e0e446368d4080d309541ba8e0306fa0dec02f8e2519ca018c059824504921cdc0928dc31bda079c18092e11c32044c04480911c3a21446c3821502e6183403480830cea0c7c16c82f903f6078c9e441138a5e38ba048c29706c20fba034c5f30bde077c4c580531c42346c0838103095e368467c85bb08fa26d202fc17900be01a46ed83751c0602cc12685212e2238ca034c05f19ca08fc11d824100d2380c6e18e330f061484295837308ae0b12034c23f0482380cb898e3280bf017c6a0803702f201642fa85f100d2376c02582230f8205846d0816b0122346c07387b7085e15ca048c16b0bea17c40348ddb04461fe4025805f1a8200dc2f996b51afe044c3d9809107e505860b585f50be201a46ed82230ff2012c02f8d41006e17cc66e8d7f0226104a034c16d1b4201a40b0856c80d305b46d083751c06017c6a0803700b217cc2f885110a56387402680691c3210c420e88290f6e038c0b2406982f2113c0348e330bce5b82034c03702f201a4147882f01c620540298b35049e370a147c52b1c3a013402c8069086e4aba0b6c1791c2e05ac0dd94ad1afd05ae2938e2e8167339411f824d048a376c7198dc306f60df4059416787b237b20b2cccd02c3176c71440698be617c4288852b1c3a10dc20e4067847a09046f684451c65017e033805f1c06339411f806880cf4a7c67285f50be2019c3e0822300d3376c1be807680cf017c19f8e0300b2322a02fcce506f101662fa85f100ce01646d0816702da05846a08e031ac60dd494f8ddb2a2a17d42f7805e80b3019c2fa85f10bde0164712816b02ca05c46a08d631c060dd46ed82230ff21fbc94f805f867e0d6c147405980be016403385f50be617c40348d6302be058c6a08e0306ee376c11187f90fde0f0c6bf811508271ecc206c09701220ff668d83f3aa0a33e21e1c5f50bde609c41983c286ef01a46b181631c06057c6a08ce506ee01da1e1c33f051f080c6e1406980be016403385f50be617c41478d1b00d2043c09081191afe350404b81690f66380c3fc83750446376a034c06900ce057467285f50be617c4ad8956f25b614442908e1d06b2107441787f704460fca147c06900ce057467285f30be203ec14795b12ade4b6c28885211c3a0d6420e882f0fee0f0c1f9cddb06ea380c94f81691a810f0e2fa85f104450eee03f85d286cb3a2ca828f0c86a71d041a983ba84eb0b8c1cd800c83c3016c13a81e105130f0c51a41e1897e103413a928314920a244e981e10c8e19441fe428984ea1034941848913924c6c9d489f484eb103422f872708be1bd402d840d08ba1b5c25f86b5146609d45f784990f5e296c323924f090a1c041f9801b06ca273414497030e4a49fa1b2c6d72bba104c1b2445f881a1b5c37a805b097e117424c84b501ae14744e94413882612c202dc05b08f2138c2d2405b8f56016c2068a33029a2bd485f8a49107e28fa02dc40d097e016c3d583d70416505a02dc767145e1de4376805a881b288c25f84790dea103426f8a1b0a5253a42e085bd0a6e073c2a28a190b42117c2bf81bb1d6914a651184bf0ece287c294954d1449103651187ab144a12fc35a840d13e24ea44e997310c8e1944a9e8a1e881b288c3d58a250eda4c6c4e1833514461d4c25f8767143e1034b9e89d28a6f285c2d68529144912fe25f8537144a11e43d589668a6f12fc294cc351445147ea9e8a0c8a3b191ca9e89288a37284cb608a248a2f145c51e850d0f52290228bc517146e14343d58a408a2f285c2dc814b29a1143e27f80328a1b28fc3938a1688c7118c0ca8c6b0e561602280c3c511ad139e2ef800289a70dfca078380891755344fc442183164c1a1fbcad308422b4456583f7159a1554a688ac887ef0fdc3d58ad488430fdc3d48ad487ef2b4c3938ac8860b0664182414b815e052c51340238046454a145c28b12110f9e19680152e725c141a842878ec20dfa012c025227905be3c18358817705bc5f08bdf0f5600fc143848b01762f247e88bdb0dda56ac9f1807a850f02ec2888287007e3a44a688bc8850f05bc3d58be082df2f7c3b6930101772f7405d816f26da2f6a0b7cbdd0f522f84143816f15b10a1e0fa82f116f105be3d4935b17c102ee3d48be080f702ec62f87a918b60f9c01f8c5d00f62a0460786b330320a1c730407b8176317c1f3807b02de11ec210416f807e1ea462d8c5d02de0fda1f3c0bb0f56317a143c16f05ea2bc203dca290af20a1c62f83e70ae201ecba94287850e4d6c57843e7850e2bc41f38c5f0dc60f1caf28c5c87cf0a1c57887ab076e0ee45148a8109a6316c36c82f518ba00347c0954d18b101ee3d5807a850f139c62f8501050e139c62f8c5d28c22d043af87ab07cd1406a308a2909ce317c3bd97d3001a51b2273c2f126da316226ec77d16250fde7308c0e87cf00fc624936502df191c3288fae8177364c9ad8b9126da373a00dc5010036)) (q (ReplayFast.packedGroup 6 0x3be07782cb2b3260e20a2d7a1214d050e0cd829a817f009c0168783017d04fe23189d282774db4522412593be04644f686e12dd6024a08cc9df0f561ea41eb89e90126278410594d0800f466481f91e9000e43c208ad1b523a60b247da411389fa0fc2036c3bd00d9044638b8386821f229c1aa410386320a82035c73700d50166081805882171ce41a9410980de0c12065c74d0195041e2eb84e681fb0ce459440fb8ede197a07ac77d03850276045809c817b1e5405e40f382ea04ea076d5c924da04e2073c0b3126a2cb2067d7c714d102ce1e283c707ed025e06782e08123428487981c52401023e0338d8f1a5a023c0dc8db4811f0f547164067aa0a019a044ccd10f5d01b617e83971dd5019e0338329059901ae39f827680d3115c4b840679dba0f5402b405f813211c202cc36f05220a64106403bae7205bc94f40398bd2391a00ece29003a00e470c844d0076019c6d084932d9900ee01d801d09ce38a201dc01d1c5e172c0338ccf1b41007600e8d63007601646d0403b8072386401d8e250306113c71785cf0aed00ee00e8d6300d200ec6d0805f003a358c0e28e1680d3346c0e48e1680bf210c6bf403b9c4201ac2a281cf000638a201cc5f30bde00e402f8e25087602cc2008d4108f238a40348e2108fa33e4483803b1b4101ae2dd80ae80d3017c71285ef0be600e421d8e29080211e403480671b4101a62ef85a480bf00e42f985ef00be38840368da10bca01a420084790b4a38a2034c05f1c42114c0368da103060424029823900d6350421e843100d238cc70e87f9066615243f78e030122370a036c05f00ce388202fc5f30bde00e421c84011c5211e402f8da10bb6169202fc5f30bde00e421c840108fa33e423c801d1ac65b7402f406b807233942f985ef02fe01ac719843d080211e42418e2108fa33e40a18077004e03243c18d7880d705fc03584831c4101ae2f785f3007201ac200847902fe00746b1847d19f2241ca928da1036e35fa035c45702fe17d42f7806b087210c47108e1d03be37b40338da100d204243fc80530a921fbc6e1820304020cfc142828d0ac233e2033c01d1ac606dc0de8d7f2ada346a02fc1bd1a3500e601c8da1003a358c02cc1bf1c2d00ee2dd8003015d00e641287f7007601a402f80591c4a141c6a0817b2a4a00e46bf4059904a1fdc03488210f8e206c40e803b003a358c02480590bea17cc0448e21012e038c08380fb020201b46f68d1b19f2019c12482432d6e023c6ed8e031b860a143d884c50222350204bc0891c42060c41287f700d22074414803b0be2025c70e85431c5e14442e7856c812f206c412801d1ac6012402c85f1089207cc11c806d01ee37b465182571bb60d5c6e140898306114c2f2857680d317c421d8439087a10c47128e211c6638740c18109098215246ed8e571b85017e40d87dd103a00ec00e8d63009217d42f9805f1a8204440a887b100d235fc0448cf9011e210c68d408980be206c3ee801d1ac635040a885f30076207402485f502221ec425580691afe0164a8287c91a3602240c08e03068a370c1518ded049203a40364089998638bc2e48e2880d335040d5809707f9017e40e803b003a358c02485f50be655a4087811b0f6210346bf4039903a00746b180490bea17cc08a840d0f61007601c8ddb011205dc70b80691c32007411c8241047a38cc6f68145020e03f40798da0803b039c6a0803700d2386404480391bb6012c02f8e2500b217d42f882230f821fdc076825901ea37b400e8e21087e557c3dd8cf901d6541468d401d889a042c00e40f5811203b412c85f50be200e46ed82230f82039c6a0803700d2386470b804b00be389402c96c31c42113446a801d1b4203fc079c1c11a3503b62fa85f10072376c11187f90fde01a470c808902ee017c71285ef1b8611b414280ed087e110c7108e3303be09846f6852d051a33e2076c5f50be200e46ed82230ff21fbc2f78dc308da022407387fd103e1fdc6a0803700d238640bb804b00b21eec07184671c66199417d816681cf022401c8ddb0bea17c42f78119253e555419f8dc30476545a034c0692c5a3502034c05f1c4a10ec70b80391bb601642fa85f10a0e01a4412881b0fee1f741118227047a0b041678ded1a3603f4a048d7f2a3a37a467c40898072376c02f8e250bea17c4701823f04461fe43e1962d1a82022470c80b3887601a2044ce030072376c11f85f50be2088c3fc805f1c4a1ff440f80891c6658b46a08d890fde02442548dc2812317d42f78345040502262f885ef0f0e0934221866680730dd4701805f1c4a01642f885ef007238cc3c3824d0886205a034c5f30bde141c201403986ea380c1be837b19ca17d42f7806901ea0df41bd8ce50e6e02cc07380911bda01a412a83751c06017c7128059009a10d40768e2101ee022470c83e92a42247c6e1929f007235041a295e281db115446a8da101e6022470c978b092638a2059c0911bda01a412a83751c06017c71280590be617c428885311c3a013421a841d105e20a440a92bb067e4a7c6a0803712365b0c6d08e2108aa2352048c0b302b2055c0ef8e2101da14c427c8e1d012203ac0788d1b027e33e2076c0b300d20dd4701837d06f633942fa85ef02de03b40f640b380d20dd4701837d06f633942fa85ef016603d60f6835901db) (q (ReplayFast.packedGroup 6 0x9061298b010b72090c120425389722e8c9ad8ca10efa094c14d8bb9028652e4aed42538b720034adb81b503de3082122c77d1771090e3be946d05c65cec006424199424db49ad8c9905e22c0211dc281061a0fe43b44227a25a423c0df91d0844b0b8c1ea9174841f049c9fd9330840f0b8c1eb409f8d321a5c34a953d013e5d8209fc0a5046616d2067c6b914d24c6c4ff80cf0ede073453180a51f06292c09f8a24819f299c2ff80cf14d20ef435c832d0c0904de09b8b8317021db493f8b76826f04dc10381a316ee02ec57a820e840f081c107c7a916fd081e3d5820716f62df49f18b76840f2e043d48b7f0ea616b427b877b309a0fdc36c8a59091504de3d58b7c824f09eca1a412382fa58b47454103833e0fac08d812e81fb1e5428782b480e301c42088137266211cc23a833d006503d6706828b2f09030675985871f9d02ae90090f303764522036c3bd040e018c1cb8407034e0304727806c80331eac3be954d0156497c3d48793041a07a407e80f52e7252b44d88087010a05740aa93b1085619fc0918cc11b0e3424552839f026207e41428909024e040c03c8c6101ca50049d38019018903d6aa6877d03d203f407a820f066a0ffcba9420f83d2497c35086911212049c1df83d3079e0ae4660837e81eb4ffc07a420d907206c69fd8cca824f07a44848964824755343be87a90246021c0aa81790cfe45c2055d45707b602ac10740d98de21bb458f40b9801a0492046cc8726b64db45808f911931004e22c808d0026019a046c0130baa11642d381b1047658b41134013841a169c0cf839d024e0b042e885d50b9a116428885b9044a14cc54481212c5a36a45fc819d29923c2c6338fbd011a08ec0e080d91b623b4c3e887cf0fa6209c4058419083e1334268801307c61b4c05c847f04de1a3a112c5a7044908362d384590baa17441068225833e049c155926c841b14cc54481212c5a2fe46d494c9095e0832093c2250ba217542d584590b4e049c11d8241036214ccb168997048612bc7dc916484872b8cb908aec8483169c22c85d5024e08ec11285d10b56061c12085332c5a2a245fc8da9095e2b8c98a8aec848311642ea81271ba108962ea84590b4e049c112823b84723744106d62d041908e67be81b11ece58b479c422588b2049c2ea82252c5a3742112c459024e17542d38227044a3742113cf47133508965448abe811f229c047422395123c2a10bc70b0e2e0aea085c7972a0a037c9fd94351b7a015c03f810b2661085603381b0841b2a24690420994020784510400b891a5ca40054205801a5df2101c76f0ea908062da916e800b1aac34f847508e60c941c4800509fe07b20e2c6870e5d04f61918269027a5bfa063c0c720e63dbc0e49134835b0784508406180c20fec2c8419bab060a1a09ec1c50749049e9fd8066823f095c6c3405b80b6284208ac74d066e049c058408b8066022c5f9410d835a07040df8ea92dba3d4a078cfc70b763f2a075c19b022901ce09e807281d31bc497f40e5a3a6038e7ce81c1225d03261978ec8818f32740de810c813308347714063ae72069a02cc0f100b203ac04c8e1b018e452202cc0f1019201646f482011efd01660648063223a03c46dc827101c63dfc0748059225d038e172820d2db9032608f8063223a03c46dc80c91efe03a4897825100b22412064d6b301e1018e0648f7f00c60b3c8a9406380c603247bf80e9225e03c4071811f01ca0a8c19540e5823e018c0648f7f01d244bc07880e522fa038c88a82050ff21fbc101915f0c025a24b478285067e0c7c35d85612761080e08f80e3092e03c208fc0c91efe03a4390912e80c703247bf80e9225e03c46dc80630e321c341848295023d018e104913d04060b0425d806301c608943e0880d042a45d41398994842b03941c9917c8413032410a4203819203943118689088e109c0158f7f01d244bc183811f81e2038c95240c981e237a408f80f10132038c6dc80c9023e03c46dc86ab0979047e0788de90dd6080c08f9178840712ecbe440f184c60f4c8a440e581e2080c07295eb04c5039607882032bd6039489780e92d663dfa101c20301e1039610480e51efe3b54100c0e9040244ba02cc2df00b108567bf80e907b244ba104c0f10412098c04c957922f1032610680c8841303c4af58203820e45e2078d16f1c3603c476a820101d645bc07896b31da90806153914881d7383c8b780eb1efd07ee290816e809f013c89741f3857624bc0fd41e38c8e194428f41df871611da0e1d28f144906e650381e1148d06de1ea81a6835f06bc1658fba835f3e9479d83451f1506ae381870f03f5066e7b98f93058e3e720c1c253049e0da20c0c049006e31e20b9c0e9049205ca05ac36b016a0cc409386c5021d05fe6c4812482ef0cdc3da4173859650020b6c78329c20e0a0b5c54111460e7a0b3d5c9042d0596a8282e682c3138c3d7411da5724ffc08e83ae82b31b1c2524151ab92343a088c7ad015e0f743d683c9062e05441e980090e422b9475881112dae36f20a8c16502c20f740a8815882cb0c7418b94312eea0f740a887ad0e160e9c057416182ca0f74a6a800302c202ba0b2c1652e720c3c18b83d3041105961ee815102ca138c274416587ba5b5c00180af07ba5b5c0b0c15107a61c847e7415987a625920a8c4590791) (ReplayFast.packedGroup 6 0x174427181470f5a06d45e389bf1376108425c8cbb164e1ffcb878c4719c210b442584170caa13949209165241a131c37d83d3079e4e248dd417180ce07a20a3c4e30bce17a44df89bb07ba0f6c1ea91cb23d2483c90980f702e210fc9ec413d87f60b0a07dc77d08521e9a06cc27524bd00063be8793072e00040ed40cf89c6416205ec6ab005a00c43b18611055d002e001800a811b028499b4007800e145a036cdf522f1016e589832d072e0e0c445962d077a3a5a025c0a51391009e1ee83ca804329a400385170042273c04689d31f060cb41cb8783175e298a010c6f500d9001e02f802714d2001c288809300961eb41eb805b024a008405e80c3b0be274a05ec271017900860108a4a817b0e5428d404b804e017c003806d00be009c53381250096617c049404b80be009c0928a690ea6001c14289d330ce298c025848e80db033c0a3405b80da224a003c05b000e06cc003805b017a272c61a89cc817b024c00387750eba13b452789d3190e07149b6832108c1016e3d6805a800f016c0138bcb004e273c5348753011a274c28881cd0dea22144408093000e24a45318ecd0f161b4c24797510aa2153c11f851305f60c8cb4d4007804e273c3a9809304d2016c7c1953d2e7a04941df86471a620c84a2184e3003a3b343c581870e5e14541c58007253e427a02dc0270f5e016c02fc1f50125016e288814b004e07341eb8093139e29a451a8ecd09da50ac2de8c311c9207640eb844114c649a432c813d0301009e06c85111b0a009c049819f0b7214442cf814b244a44140ca81bb285601ea013c1830b72030c2888d8500be04943af805b05520efc0a5802703e247f48a281bf2139016e0f0805b03c64d92013c0930a22030c0c1805f024a24043af97890b72361437a814b03e205dc01580272b4e056c04380851de203ec33f858708d202f20bbc0c3012614440c1805f024a16e40a581f112021d7c3be97891b0a1e4c9f680fb06a25a5439c8769111205da0f8c1cf0b7d05de0f086f10dea1e4c790950501ba55449b4808104ca05dc94281f082ef16e42c285a529a2290c10d89c3077e254a07dc5b90a22052c0f08d8500fe05d479080dd0056569c2de94d10b7e219451180fb143d02f60f0847103e1017e3be81e12f121bc42dc8d850dea1e4c00a839710563b1c7c184dd046607fc0bb815b06160f4c11484fd0b1a160c01980871de219fc05e805f03e32e9c0f1805a830716e406185111b0a1bd43c9809313a60f04c2f8125002a1df41cb882b03fe056c1858ef10296008c75a93d30341030e3d4818313a61eac1eb86f1036a1df42a68a21146214641e680c2830703640c187a91441060e04985b90a221ea40da854d0ada0b04c34883927f6533463f40c38f560f5c52f8af5145d024e4f8818313f627f40618517250227fcad289f90dda1de404940c3830627ec06183d703c204dc4f8959d13ea42fc4f940c393fa27c406189f527c6060c4fd40c383e2145c0c180c313f5060e0c187a913fd07c60c189ff0b7227cc10594d113f61ba4ad5418393fa1c9c4f84147842229720a0d451122a5dba06cc7ab07ad030e57a89f2812714644f9404b8ede19443698d0b01ee5d44bda8ecd2f86012c11e843302e25004480885e811b27fc16a8a2480870234021931b018611ec04987ab029a075437a985f04862e32061c043011a4c6c06184b9178d030e04680432636025c061809327525c845d5931b012e0294313879e8187617c0618bc6811b010c98d83f7011a1244593408d8f5603640a64043807627345368043029a1eac55b83c7267629f2021c1ef14f900ee14286f500860bd404681f1007605041e984590026175411397391b325db41dd94ac8283116400985d5239626941ec800902825ce4426802f06fe1e040a892bf030608da01dc285007602340f8804305ea138c90b84e307aa0f4c07296b31dde47446cc8097023615e40a341f180761f92046c04300764d6c534404393a600ec02183f7164e15e4141972101262c240468405030e03640a6959d15ba528c57c40d98dea07541218aea811b00ec59386d50d6e010c1fb8579011a274c009800c808700ec59386d50a0100ee3d5804303ee00ec00689d28077010c35b828503ee024c3be87ab029a497c34880d915d61924be68b190c8e08840f895d300761d341c0838b1db20f3c1a395c907ed00ee35b8285008607dc3be925f0d22024c06c864916321eac0a68aeb2f9a191c11095d32a9a1e4c57c8af5217e0904584825330260e84971803b0c3207e41e7896284a7130c2a285bc84432bacaa687ab029a186c30e873715f24b8c57a82410a72331c0bc983683ef1df40fb81dbaa9a076a0fbc77d0f56274c1718ec68087099c36c82f50f56053435b82530c46553412b8093001a010c0fe81f705264d1c380975f0c8e38dcbc98847043a1f1411082d284af1df44158397008607c412b425384b2094c13386d905ea1eac0a686b701265c1ca3281f1268e6064baf8b8d0c8e1eac049814d18722f3c51186cb001a075430e861b2ea6006497187370946604a12cc77d03b5094e13382f50efa51940f88253072e20ac12bd62d1a3d094ec2f8092848328fc12081b50d66308436b825319422eec0468ba2848309043d6814c84a712dc120c1d5184209045d1943f19421ea4121d2ed0369)))) (q (q (ReplayFast.packedGroup 6 0x29cc0d780c480630e7caa6877d0f560b0405780c12a8605aca55803105de56a2060c023059603c47bf40a78582000403880b905ea1eac05384a307720b8c10380c1019e272423289c70341033e9f189c281830b8c1dc82070946061c9fd80c1139251f44e240c18b0e16b44e38ed6817302e402e877d01825d4c1d483fe818301746558dd08173000403882f50f560b040d887a527d24fec07d928d1b9a0f5c26189c280e30b0403880b910024fec15840b98f5602d61ea945707b603b2038c2c100e202d419a820f01c902d63be80b9010a5a5414d83350f4a01c4b1687ab058203641cc8125073e083c12780b481730cd43d280712c5a1eac160877d01b24c6c2bc8125014e0f3c1078d87016b403c36f81c11c71029e1ef92770ae226c4053812103d501c6b1687ab268a0f54a2b817507b60bccae48071025e084cba98d1d017101c6a198166803309e400c406b8f56027202dc74500d500fe083875a805316b4123401980520c92000c03f00b6061c9468001003228844e5841b0325016e00c95ed1442000600c80010352305201fc0011732079400cc019007e02d4038800100b631ea038c001016a2e6451880710b5a1eacbc480af27f65d4c60a8af703aa0f549a040b5800202945a380b503ea31ecbc4985f15ed02d600085ad03ea31ea01fc00100f500660008019036a1eac01f8c7b06822e6201fc03f0f5606d40008c7b15ee0bc45168c72807f1eac0da800118a231ec1e387712989006600c8001007d0066000801918f607d402dcb9926b64db457b82f118e50066000805b168e28c40ea800d2f12006202dc0010af20cb41cb805b09ba2264b9c836d016a28c202dc001173231eca1f805e80030004315805a800306d43c980cf0182044400083e500b616e40068125082a291a000c111019e03043bd946d0002044cc2f83c104d651d408c4113afce10545614111819e030402d85b9041616b4052984d08ca4fec088955313a50446c2f83c1267e2cea060c0cf0182016c2dc820b02222e2c3bd85ad28da0fdc2dc941701ae04dcc1793fb01263f2c0ea829f1efd04460608ba909de4fcc4fd40cf8182016c2dc820b0b7e075400340c180b616e410585790182033c2d6800d148e42fc51040cf866a15e498d877d28da5d4c59883d3041e0f3c1cf95d30b7e0754092811513a503062bc805b0b72082c2b680c1147a075400682252429030602d85b9041615b42bc84ed0ee20304a4a800d1cca0d0c09240c1866a1df42dc820b28da489c1078fcb038250aa05accc101b1016e06780c100b602d44e98579036a138456140b5819e518419d80b500b60bc40da936d14be13845b5405b8676016c06780c1016a2bfc9b682f1192d033e06780c107ee0cec05a805b17421dd4276875d038a4db4190826d13f1033e19d80b500b60f14067800703120b5c34583a2819f0cec05a805b0a1a016c0608aff067602d41e288b7151e619c4d140c186764d6c05ac0b50af2299c5b9805b0182327a05ac05b193e299c05a8b73018313840da40b5836a016c64f8bc514ce0e5c196833f09da26cc4db875d0a961dc4766814128a214243c683bd025a04cc21e824d156a0db4b4d86c104d23e7a03bc1871cf1016e02d807709de50940da407780b60cec243405b8f060cec057805b14ce32e400980a51662258406780ae80b7016c0da876d00ee07443b69499016a2c1c178936d196102d693f9499015e004c98d959d080a4db40c3879b016a2ab45b584f3294102d61788ae880ef06d402d8313036a1db41e29597064649d44f4405b8f060294523857917524ea41e288b7160e2a6471e805a80e35df4a4a807080ab45247d681c12401009eae4800f04a2228c1a5834d24ed003e3d68721015e0f4c1ee8055001e02ac75880c10b3d003e013962d00ee003c2cf407787a60c5c08883d90f5205fc6c48ebf0f06047c4d6400f8f2a009cb16805507a6044418789d3062e0c6c1ee85a50b0e1b1c0078f2102961ea429a83d90e160a942b8846b0256222c4fb4027861e01dc655802680ef015405783d302220c3c4e9831b07ba3ad41ec87a9028d01561e9830f07ba15b402a852700ee167c6e895391ac901de29285270f52044418789d3062e0c6c3ca8077004e0f640a8870b016a051cb63812a80ab044405783d3062e0c3c18d831d07ba02ac57296d72a72085c0a883d90e1602d409296c71cc626b40908179153e167c2d2803300aa044a094c12102521cec1bf87e12b1d06567d19095037a44da095c93106ce0492080cebb2bd1032e1ea921709d2167c202800702561cdc3a2873f04be032c0808b2e819713a42cf812b0e6e1d1439f830b0b4a11bc9fa80ca831754142748ccb2e723a020c0c18127f615c20c0c18127f611420c1c023015d0606c1d80aa82c31bd40b04177aaa62ed20b8d4270749059602e93d31ba1032e2cc80cb1069044ec1b8112828f03b42354115835e3a8a05bc7810c7d02763d681b514d202dc00982410ba202742718c4726362adc01d930b18160cd4936888907a63384193821d007a0594aa440b794d202dc65d818b2bda311a05bc09d09c60184481803b016d02760a384e314d22f1c3d681b502ee12e45938171033e0454687978d0d66311c36b8181273608c43c1847527da02720c0cc4704822224670842d275505de53480130482) (q (ReplayFast.packedGroup 6 0x36a41e9858f0026069421f8d991a461bec6d2970117f2013405194ad1ba24fec9f7812f028e1bbc69a8a3a8147021c03f840927de34140b98d20813b587400c40978142036c0408128812305642d24077803201440538075830e002a029c7ab05c5012600c950508d202b40b28365005f125475040198092014c00c80532a0a001401784590092017494f806d9336017e7a38238805f0014171802e80a7012400280531d024a7c6654053805e014c171800480a701240028459059900be0248005005e4a7c70680f91fda138c02981d5015d014e86281c72a0a3dc2024c04907aa43cc00292010122071c94f8fad2a0a2cba024c5d5005500e602492e8806f01440b540338b66004c2db401f8f56003200ec1e92a0a062c02b4019aa0a07a2005c01900160014057801d077e007c01583d3287e1e540ea912f00b245e42c583cf227a454c12483c10fca040c04b88c7158e230c1c693f70aba16fa00fc3d5003b00140068005015e07540058033304e515c1ee8d0f003247348208039006e0f6c8f5824903aa48041e087e505fe1fec00f92fb0b7e03dc26540198016001405781d50032343c00e803307b6609c1ee9457001a47348f59041049200dc0b480390fca007c97d85bf01ee0afa01cc2850f92084c8cd4033a292161c8a3401d87aa001405781d5001600641e9801d077e0a143ca802b00b245e41e7858b227a454c12487e50206025c05980e7071a23bc479900902ed00ae0068004803b0f548968587225d006600c8005015e0754006801c80330064002401f8092011c0e5400b800a02bc0cf81d5001500761ea90d28017002c1ea8019801a43ca005d0d305c64312002c093024a0c8c002800b0032292401c8a4a8033024c092800b082a49cc51a400b803e029a002c01f014e024c09280c3000e014c00f8125012600ac00583d703ea29a4442800f0ebe13dc3ca832301d21e0c0028019077e273c019801d07be1b041348e792b26298c1c58ed90692063c0dd81710ede14143c592c30cd25ae42e04053824a024c06180070f060494049801f005607d41918005077e273c03b80aa8017169c00d800a800b003c002402b803e01440154039878a13c2015c01f014e024c1eb81f5039e00ac0e18a128057049404981f5018611bc00f8a6928ae1e5409280e902320efc10d83db2c6628d414f820b1f2d007e049801f039e00ac01c83d703ea06cc9768a24807300ac003959d0f56024c0f081ab09b6284a015c01f012600ac1eb934503ca034401c8a190b3e130c907402b824a024c3d581f51496105451a401f817e063404981250646001c01585ab30be274c02f809d11022214bfa8a25003e39e45319867139d00ae00381250126030c3c18007031a006c05f802b0a721d1427592d7033e123403693c5012602ac1df83cf07020974c2381a08057001c00d848d00da03fc223802b093a5e0ca71838527d100ae003801b091a111c0ab806d01fe554406f80530056028c03a822b05dd01b6003801b0006067c03640bf831a001c2d384f70f06006c24680bf2b52000c22380b11a1e126a0c6c18d07ae024c092832303ea1accc2f89010366221451284c31cc260641258a3529a217042a9855703b2500473c81bb2dfd06ce092809330be274cc268006831b03440cf84810b3e451c0dd90f081a30f5c0498125077e06340f0879330be274c1da86f103ca034450c8a070dae096c22d8fcc831b07d40f28a4a831301441eb413da17e28d207dc753076e142c0ef878c81b3098c77d82eb1ef1027e2d28060806708d404f92612a7a210421180fb0e720c54174400584e21e5408180e9028603640c480332a0a2234002888f0319009e37a8026800304f4000400b801600020d8c6f51825027e04f8000835f1bd412141ab8dea08220d4c1ab000105660ac800083431bd40dc40398dea00e20c6c97f0001003e007800083131094000417f8dea0dc20b5c3c90001059e37a8f2c82ab3d24000415197aa00020a5c3950001051e37a8ee082874dcc000414186c6000206ac6f501a904de37a974a82670bdc000412f8dea0992096c6f5125104ae2058000823f52fc0004119857a0002089c6f524d50446152800082070a7400041018dea19fa07dc71d000103c6384800081d31bac00040dd8dce000206cc6c90001033e3638000818b1b1400040b98dea1bca053c7a9000101c637a868080df1bd433b40518f5a0002019c723000100c63d4802780621eac01389d30066576c10240338062009c4e980010f561df4019805107720ea4057806f007629b2037c7a703de063457340518efa1eac018802713a65d4c019c79705c6003400a814300a100c6936877d0de20f4c1e780e926ce2704018931d011a3d5a018c77d309a065c06e807f02b6531a013c03107a65d4c01883d32b9202e4053806f032e066401984fd0f5604041ec82c12a7201c41ee800d09aa161c1eb8ef701ae0824013839e817300c41e98570814f00c41e98f0700620f6473e40718efa0914aed81430205011658b8044806300c498d83d50f56515c038857107aa57241ed87ab2dfa04bc0068213024a32ac4d6407180620f54ba94031800201c417a87ab05821df405c80a70f4e5534350824526360cd41d69331041e128c1e78121253e0e7cae98031295a2a54043807f02aa19fc2e980c107ae) (ReplayFast.packedGroup 6 0x11203ac09b014201d203cc00700865acc7d84047ad664fbc041807f257e01e402380d480fb0034003402f800e5acc5448031006600ba03cc0072a0a55446fc4075800e010cb168964809b533400387e5009a042a023c4d900d500e6a30800d058234846d497851ba217341e783d3008e0704a5681a525fe0b9c6cc8079045e021c3ef96cb1b49008601c800780fa145c03e80070042003c03a930f26da4a0436886e313a600f411a8a1e80fb01d403e808f24e6024a047c07d00ea4c540c3819326b601d203ec0210312008403e808f018a01d4010935b13a60004178813a811f01f403a808f14b64d6c4e996eb05e21b6c52b408f80fa4c6c1fa85b9011e1da40c2408f824a0cd403a8a491392167cac1935b0d7a07f410c89d30c9646a44208a4480fb01d42dc8799000a02940cf85b3003901d601080a70512289403e804d14d228d41058075000e29040e6856d09da03ec2da8503024901d603e804d0b4a11bc5348a3504160f5c010800f09ee01d498d8133139e274c36082670dca16f425d83350f0608b43b4811f14c61dbcbd68203095a0e2cb7a862e80fb01f404c83d7144a28d4534820b011e505c509408f80fa026451a8a69041628941eb84f70042033c23789ab0e6647140478021263604cc4e789d30d82035c6948fc9029e148c2de84ad1f7d023e09f800480fb2904534807d07ae15342df85bd039e12ec2da84b280fb0084028404d88b2000a01dc02700e900860108027012601340108027000e1dec16d803a804300ec01085790125008601d839d05a2008201dc005263601f44e986d9011e00ecb7589cc8077023c03e89d30db25bac01d408f80fa274c36c81250d66001401389cf05ea1c0425d8293015a5c1c52e816103c2289450984d90836292a03ec005004e027409289cf14d23e2452e87e502c207845128a130d96023c001959d076211bc2ea91c500f9023e0028027027a023a04ec0050daa09ec3599319186a21b204cc5a7000501f622c807d00a1023e5258c35149101f60f08007004e16dc1d885d100fa06b40d58a130dae5baa03ec00724da001c01381cd04f64c6c1e982ed17360b9c36895490ba601fc0b3879b295a04b4022406b8006191c2d385a900d602ec03e8499183101f636a97450f3501ae32380030b4e01ac6438c35048101ae00185a70b5201ac96881a30932308a00dc5d50007006c0028003003a5bf40db401b803a065c19a800309c60f5410f83ac800701f40528005003a065c0c2878309ee1da400d848d0292000cb94939b016202f4177401b80fa0294002801d0332567498d80cd0f062cc427193b3003501f603e801d2a0a023c00398350236028a047c4e3003a01f403093fa80fb138c67b97390f2a1eac00e81212d6a52b4246800300fe5ca403d806104fe042493b807d276601444e9801d2ada52b403f808713625ce4a9a93df0262079c06483d3022a049203ec0990ba60ab40788763017101ee00e800712124eca03bd539008501ce0cf804a80b308cc02c404d83ca1eac026807b00e6082c05781910b7d01ce026807b0f56082ca6880ae809b0134013819f003a16ac0a6807303ca292461581d5035d01ce04981ef1719013601387ab033e16bc00ec04b0022179c026801d000a0e5c0b6800700e6138c033404d809a001402583d50ae10136b1681a707aa012e66d81e903ba541403b804d0022001402581fb1995012e002800300ae1eac028809300421b540d3801924e61404025407780ee0134002407780ee541402b8579000d01de2718011819600442cf9179221206ec914402d8b42023a00ec79726224d9c34c86a119960f440394011803a1014008401d805a032c2cc84f72c5a101400e8006802300b406580110b3213dc2ca818b000d00b6065802d199501d60528004805b00b42028004805b01d40a987952c5a13ec01684750d3e1aac03e80fd07ce0df4bab80e107aa07a203ad62d08de101400280a502b6001cad8807f1d8a169402b406f8466001202cc0270009013619a81272661012608b8144808700bc745402b80861bec0ca8787249900a626b88010df6011200cc3bd0031007e181880327ee007c92b92431e2e47ca00fc7df0866492a00cc3b90009002e2678ddd0099001601583d50056006400281870052175400f800a805300ac00c8843005200d690090a103923eb2014c0190056343c0cf8cdd024213dc05884e3268a00d4014829f302500d600c819f0056337427b81211a1e02c42718075003100ae0158019000a012400280590032067c2c3802b07b2027401a800912120c44183812880b300640cf8587005600141ef92b9200a11a4a828164809b56cc83a404980aa60d4a82811b12c900e6028800c805700ac04e8049000a05f4015804d013a01dc02483bf050a001401c8059038204d479d405987a6039403c8ed51efe403402c83cf1df501660238169049205cc077847909924b2c78d403980560064c1d8077009a067c0028049013a4ecc2c583bf114e0adc3f284a327f600e4154810c807313d415b908302be01641e9912f00f20f3c0378efb22fa39643c38443007101be3f2954d27f601bc3788a42805700ac026c09d0092001402685d1020e4eca026c0050032067cbc683bf009201dc04e804d0b9a028e27193b2809b0a144538003091a401477c8f0b1e3a))) (q (ReplayFast.packedGroup 6 0x2941cd85b4800700342bc80010baa0074001819e800300042bc8005000601ca002c0010af2002427181a70026018c10a811b306a002a000c009000200141cb839b0fca0082004c3d5001200dc00480530066002400c83d5079e0f4c0008053001e001419683ff002202942da4011800a0cb400a845900265ce400b879503da37c40084017833e004602b899b2d66017a007c73f0f061e0417181610ba21734007819f00ce067c02e962d00d9003e17180050ffe10b40089859002e0d7cb9c800f06ba0852007cc61000a0cfc1bf800f1da201240638801170e10fc12486fb2d3601144a582550225005e0358df880230b8c4cc80112d6611a46e84011b00a127c0d88df906ba5ce4014400980020f540398003002e00243be87e48013005c00083d500e6000c00280a507a60f3c00c80a7015e075400d801f0012080401f8010803f01cc00180af03aa0074b338011800a01cc052801d067e0044b1696b530760df40d280eb01b1004689e801d000a0cfc0219083306a025c0b1811b0021006e0398003114a02ba00bc001000a0f5403980a5003a229c1968015079e0ffc1ac81ff2c5a162403d401185820362007cdcd09ae067ca829835023636a42c38f1a801b000400240098012003425d801b08de00041f0800500220584067814b01d202241c7827d021e4fb400b80432a0a0564a908040801b0034004801b09760004057856d02c2003c02780f70ada02bc007804f000a0cfc1cb8025003e0bac10680c0803f0accb16810480370004002800d00120e5c2da80112dfa0f546c4400d89ee1e54000816f00090026004803b014d0026057800d0012014c0034009814e130c00484ff001a160c2c6873f0e9a1cdc3ca8d85004e074c00d8c7f000e58b407a401b81e6520a006c0a7004e01bc05380af098600342c4801c801b02bc0e98d8524b1002602c80a6800315e4004801d000e0034004801d08b24c4414085710002007c1e7801a803f175400e401b800e4d9c208802f13350026004801b016a00240038579003600340219505000258740be401b803600041e784e323fd006e004857926360004ae6837f00360144271801f006200ac12a80228063001ca82961d1e1500ae7458801008a174437d84d68047001c09781010ba6021c95f8f0a803f0dfc1e9825101d9006e00083d50baa4802004c00907aa15e4004812119ba001c00092772a32026400692008013002498d801b0ba62a2403f80992959006eb1680070002138c78540098012006c2bc931b00022ff4bb38007001a048a00dc01b0b3e00249fd8579000e003400d931b0002007ca56807f0ba6048a00fc58b02ae061400f80af0b4a1da401186cb2021007e2e980830aee060a00dc5790002001c00692288013000493680072c5a0b8c00480610445002693683d304f6048401887970b4a0024176803d03e602341be86cb0ed20192004c7e501d1000600d801f0012000402a4021801e0f7a004c579001201f2000c01f0002006c00480310fca15e40108180803f006c0048001000e00ac171801f27f6010a00fd62d0056001c00482e30036011c1e7803100121f943cb962d0056048400382e307560f4c19a931b0036000401a80390f061e041be940f2ec6021c03f815d28122d9407193b31c76162c0a081a9155210ac6848efb09ea007c39688b10a9a22ba01cc0010012006c98d833500560eac01887e5079e00d41e983b70702574cb16800705c60eac057803928ba5b3c0bc857700d204ac22793b302aa024201cc00703aa00e408885a5276500e60d280f1041e3184012804f2762030417540358242001c17185d32cce020c040807f0222134ca5692db0aee0374ad48837046d00ae0038009076e006c006804a80370f5493b82810d561a742b883352b920f6c00480010af2001ca2b80ed025205d4a0794ad2a32134c0698b3911ba022c05b860f001a08ecc0a80948013000400d8009003a56f400183d5066a0eb4a8c81210069006e004801d0002138c00d8077008637a401583df076e00e2015c009008600041e781808037002400e8003024215e400d80750339006e0048001000e007400183d509c6006c0218a89253e4eca00dc01d1bd200e2004c579263617342e8805109c6175400080070026006c015804d253e26c400483de809b001c026811d257e0214076404daf0a37a46e8402ba636006c003857900020f4c1e7807900e257340268de90ba62004097802b008901c6003929f024252b40548087010a01fc2e984a71bf21b2c0384079800e15e498d80010062599c026929f295a37e4043808500fe0404a0487811a423dd46c381c10506213c537404d800e15e400080312b9a58746e88df9009a066a00dc00700021e5c20893110ae21a643508281079e006c1a78057005f58b409c83b300b9006e9888699000e00042508de900bd00060038001006200cc93683d50036138c00093672636518401780399f62001a00dd26d07aa518498d93670002001c00d803902a202342cf8078808f2a242cf93b2803700c401940018002006c01cc0310fc9000600d800728c20004067800d013d006e028926d000609ec003845900364d9c2e8809903320bc419a931b28c20f4c0478047253e52b41dd8038811f000c2e8845907a60f3c1ff804706fe1f84af084d71002574c09b86fb02fe) (q (ReplayFast.packedGroup 1 0x742d8805b02de1a54353802d0b3e129a002c003001a000400481a72c5a103c1cd8579000a0074687838f07ba0e5c3f28143080d0016001800d0012) (ReplayFast.packedGroup 0 0xe00340008009034e05ec2bc839b0006393c9f28005033e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37780 : (runProg 6 (evenMask 217) (s37780,get4 s37780 0) p37780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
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
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h30 h46 h47 h62 h64 h78 h79 h91 h95 h96 h103 h106 h124 h128 h190
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u190 := posOk (f:=f) (i:=190) ((endpointIff z 61 (by decide)).mpr h190)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3531 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37780 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,Z7071,(R u1 Z4 1)⟩,⟨Z887,(R (R Z4838 u78 78) u103 103),(R (R (R Z7738 u30 30) u47 47) u95 95),Z887⟩,⟨Z1735,Z5698,Z1735,Z1735⟩,⟨Z2576,Z6486,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z169 68),(R Z4045 u78 78),(R Z7198 u46 46),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R Z5149 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1945 u46 46) u166 166),(R Z5793 u124 124),(R (R Z1945 u46 46) u166 166),(R (R Z1945 u46 46) u166 166)⟩,⟨(R Z2718 u124 124),(R Z6722 u95 95),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z371 68),Z4486,(R Z7384 u46 46),(R u68 Z371 68)⟩,⟨Z1205,(R Z5282 u124 124),Z1205,Z1205⟩,⟨(R Z2131 u106 106),Z6002,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2883 u64 64) u184 184),(R Z6843 u30 30),(R (R Z2883 u64 64) u184 184),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨(R u68 Z589 68),Z4670,Z7495,(R u68 Z589 68)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5529 u124 124),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6254 u30 30),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6944,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,Z7107,(R u65 Z25 65)⟩,⟨Z940,(R (R Z4855 u78 78) u103 103),(R (R Z7783 u46 46) u95 95),Z940⟩,⟨Z1799,(R (R Z5722 u103 103) u124 124),Z1799,Z1799⟩,⟨Z2611,(R Z6545 u30 30),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z212 65),Z4186,(R (R Z7254 u30 30) u47 47),(R u65 Z212 65)⟩,⟨Z1113,(R Z5175 u124 124),Z1113,Z1113⟩,⟨Z1971,(R Z5815 u124 124),Z1971,Z1971⟩,⟨(R u117 Z2745 117),(R Z6745 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4534 u103 103),Z7423,(R u65 Z424 65)⟩,⟨Z1235,Z5306,Z1235,Z1235⟩,⟨Z2219,Z6070,Z2219,Z2219⟩,⟨(R u128 Z2905 128),(R (R Z6878 u46 46) u47 47),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4696,Z7540,(R (R Z649 u78 78) u79 79)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5555,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z6309 u30 30),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191),Z6985,(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,(R (R Z7134 u30 30) u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R Z4875 u78 78),(R Z7819 u46 46),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),(R Z5746 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2661,(R (R Z6592 u47 47) u95 95),Z2661,Z2661⟩⟩,⟨⟨Z254,(R Z4242 u124 124),Z7295,Z254⟩,⟨Z1129,Z5201,Z1129,Z1129⟩,⟨Z2035,(R Z5840 u124 124),Z2035,Z2035⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6776 u47 47),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4578 u106 106) u124 124),(R (R Z7444 u30 30) u95 95),(R Z487 u78 78)⟩,⟨Z1290,(R Z5374 u106 106),Z1290,Z1290⟩,⟨Z2240,(R Z6129 u30 30),Z2240,Z2240⟩,⟨(R u121 Z2938 121),Z6905,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4728 u124 124),(R (R Z7643 u30 30) u95 95),(R u15 Z713 15)⟩,⟨(R u15 Z1567 15),Z5580,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),Z6358,(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3357,(R Z7019 u47 47),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3996 u78 78),Z7176,(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),(R (R Z4895 u78 78) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1883 53),(R Z5768 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2681,(R Z6662 u47 47),Z2681,Z2681⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4375,Z7338,(R (R Z333 u79 79) u103 103)⟩,⟨Z1165,(R (R Z5258 u103 103) u106 106),Z1165,Z1165⟩,⟨(R Z2078 u103 103),(R Z5867 u124 124),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2820 53),(R Z6809 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4619,Z7466,(R u4 Z551 4)⟩,⟨Z1332,Z5402,Z1332,Z1332⟩,⟨Z2264,Z6186,Z2264,Z2264⟩,⟨(R u57 Z2954 57),Z6924,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4789 u78 78) u106 106),(R (R Z7682 u46 46) u47 47),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5671 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2496 128),Z6422,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3424,Z7051,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3551,Z7077,(R u1 Z11 1)⟩,⟨Z899,(R Z4842 u78 78),(R (R Z7744 u30 30) u46 46),Z899⟩,⟨(R Z1760 u106 106),Z5704,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2597,Z6502,Z2597,Z2597⟩⟩,⟨⟨(R u68 Z173 68),Z4122,(R Z7224 u47 47),(R u68 Z173 68)⟩,⟨Z1079,Z5158,Z1079,Z1079⟩,⟨(R (R Z1950 u46 46) u166 166),Z5798,(R (R Z1950 u46 46) u166 166),(R (R Z1950 u46 46) u166 166)⟩,⟨(R u53 Z2728 53),(R Z6728 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4496,(R (R Z7392 u46 46) u47 47),(R u68 Z378 68)⟩,⟨Z1212,(R Z5289 u124 124),Z1212,Z1212⟩,⟨(R (R Z2157 u46 46) u170 170),(R Z6018 u47 47),(R (R Z2157 u46 46) u170 170),(R (R Z2157 u46 46) u170 170)⟩,⟨(R u128 Z2893 128),(R Z6850 u95 95),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u15 Z602 15),Z4677,(R Z7508 u46 46),(R u15 Z602 15)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5537 u103 103),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2328,Z6270,Z2328,Z2328⟩,⟨(R (R Z3073 u64 64) u188 188),Z6953,(R (R Z3073 u64 64) u188 188),(R (R Z3073 u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,Z7113,(R u65 Z29 65)⟩,⟨(R u91 Z948 91),(R (R Z4860 u78 78) u106 106),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u91 Z948 91)⟩,⟨Z1815,(R Z5727 u103 103),Z1815,Z1815⟩,⟨(R Z2635 u179 179),(R (R Z6553 u30 30) u46 46),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4210 u103 103),(R (R Z7261 u46 46) u95 95),(R u65 Z219 65)⟩,⟨Z1117,(R Z5180 u124 124),Z1117,Z1117⟩,⟨Z1975,Z5822,Z1975,Z1975⟩,⟨(R u117 Z2750 117),(R Z6761 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4540 u103 103),Z7428,(R u65 Z431 65)⟩,⟨(R u57 Z1254 57),Z5333,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2223,(R Z6085 u46 46),Z2223,Z2223⟩,⟨(R u57 Z2922 57),Z6887,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z654,Z4707,(R (R Z7561 u46 46) u47 47),Z654⟩,⟨Z1479,Z5562,Z1479,Z1479⟩,⟨Z2430,Z6322,Z2430,Z2430⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6995 u30 30),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3795,(R (R Z7142 u47 47) u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4880 u78 78) u124 124),(R (R Z7827 u46 46) u47 47),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),(R Z5753 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2667,Z6610,Z2667,Z2667⟩⟩,⟨⟨(R Z276 u78 78),(R Z4270 u103 103),Z7299,(R Z276 u78 78)⟩,⟨Z1135,(R Z5224 u103 103),Z1135,Z1135⟩,⟨Z2042,Z5846,Z2042,Z2042⟩,⟨(R u117 Z2783 117),Z6782,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4587 u106 106),(R (R Z7450 u30 30) u47 47),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1311 u30 30) u154 154),(R (R Z5379 u106 106) u124 124),(R (R Z1311 u30 30) u154 154),(R (R Z1311 u30 30) u154 154)⟩,⟨Z2244,Z6140,Z2244,Z2244⟩,⟨(R u121 Z2942 121),Z6909,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4760 u78 78),(R Z7647 u30 30),(R u15 Z722 15)⟩,⟨(R (R Z1575 u27 27) u32 32),(R (R Z5653 u103 103) u106 106),(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨Z2484,Z6370,Z2484,Z2484⟩,⟨Z3376,(R Z7027 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4011 u78 78) u106 106),Z7182,(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),(R (R Z4902 u78 78) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1891 53),(R Z5773 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2691,(R Z6677 u47 47),Z2691,Z2691⟩⟩,⟨⟨(R u4 Z340 4),Z4406,(R Z7349 u46 46),(R u4 Z340 4)⟩,⟨(R Z1177 u95 95),(R Z5264 u103 103),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2082,Z5958,Z2082,Z2082⟩,⟨(R u117 Z2834 117),Z6821,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4645,Z7472,(R u4 Z560 4)⟩,⟨Z1336,Z5407,Z1336,Z1336⟩,⟨Z2273,Z6206,Z2273,Z2273⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6929 u47 47),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4795 u78 78),(R (R Z7693 u30 30) u46 46),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R Z5677 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2500 128),Z6442,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3470,Z7057,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3583,Z7084,(R u1 Z16 1)⟩,⟨Z908,(R (R Z4846 u78 78) u124 124),(R (R Z7756 u30 30) u47 47),Z908⟩,⟨(R Z1764 u106 106),(R (R Z5710 u103 103) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2601,(R Z6518 u46 46),Z2601,Z2601⟩⟩,⟨⟨(R u1 Z180 1),(R Z4148 u103 103),(R Z7235 u47 47),(R u1 Z180 1)⟩,⟨(R (R Z1098 u30 30) u150 150),(R Z5162 u124 124),(R (R Z1098 u30 30) u150 150),(R (R Z1098 u30 30) u150 150)⟩,⟨Z1959,Z5803,Z1959,Z1959⟩,⟨(R u117 Z2737 117),Z6736,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4502 u124 124),(R Z7401 u30 30),(R u1 Z389 1)⟩,⟨(R u96 Z1219 96),(R Z5295 u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨Z2897,Z6858,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z612 15),(R Z4682 u124 124),(R Z7518 u46 46),(R u15 Z612 15)⟩,⟨(R Z1418 u27 27),(R Z5543 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2342,(R Z6282 u47 47),Z2342,Z2342⟩,⟨(R (R Z3078 u64 64) u188 188),Z6965,(R (R Z3078 u64 64) u188 188),(R (R Z3078 u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R Z7118 u30 30),(R u65 Z33 65)⟩,⟨Z956,(R (R Z4864 u78 78) u106 106),(R Z7800 u47 47),Z956⟩,⟨(R u4 Z1822 4),(R Z5734 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,(R (R Z6558 u30 30) u47 47),Z2645,Z2645⟩⟩,⟨⟨Z236,Z4225,(R Z7274 u46 46),Z236⟩,⟨Z1121,Z5186,Z1121,Z1121⟩,⟨(R (R Z1998 u47 47) u167 167),Z5828,(R (R Z1998 u47 47) u167 167),(R (R Z1998 u47 47) u167 167)⟩,⟨(R u53 Z2754 53),Z6767,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z452,(R Z4552 u103 103),Z7432,Z452⟩,⟨(R u121 Z1270 121),Z5356,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z6094,Z2230,Z2230⟩,⟨(R u121 Z2930 121),(R Z6892 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4712 u124 124),Z7576,(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1497 u95 95),Z5568,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2450 u79 79),(R Z6333 u46 46),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3317,(R Z7004 u95 95),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,(R Z7159 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4885 u78 78),Z7835,(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R Z5757 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2671,Z6630,Z2671,Z2671⟩⟩,⟨⟨Z281,Z4286,(R Z7303 u46 46),Z281⟩,⟨(R Z1151 u151 151),Z5231,(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨Z2055,Z5853,Z2055,Z2055⟩,⟨Z2806,Z6788,Z2806,Z2806⟩⟩,⟨⟨(R Z517 u27 27),Z4604,(R (R Z7457 u46 46) u95 95),(R Z517 u27 27)⟩,⟨Z1319,(R Z5387 u124 124),Z1319,Z1319⟩,⟨Z2252,(R Z6153 u46 46),Z2252,Z2252⟩,⟨Z2946,(R Z6913 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z759 15),(R Z4768 u78 78),(R (R Z7656 u46 46) u95 95),(R u15 Z759 15)⟩,⟨(R u96 Z1646 96),(R Z5662 u103 103),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u128 Z2488 128),Z6382,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3385,(R Z7034 u47 47),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4027 u78 78),Z7190,(R u68 Z161 68)⟩,⟨(R u117 Z1053 117),Z5076,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1907 117),(R Z5778 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2698,(R (R Z6692 u46 46) u47 47),Z2698,Z2698⟩⟩,⟨⟨(R u4 Z347 4),Z4418,(R (R Z7358 u30 30) u46 46),(R u4 Z347 4)⟩,⟨(R Z1181 u95 95),(R Z5269 u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u57 Z2091 57),Z5974,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2847 117),(R Z6826 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4650,Z7477,(R u4 Z566 4)⟩,⟨Z1340,(R Z5412 u124 124),Z1340,Z1340⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6222 u47 47),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z3002 57),(R Z6936 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z864,(R (R Z4815 u78 78) u103 103),Z7706,Z864⟩,⟨Z1706,Z5688,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6456 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3491,Z7062,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3609,(R Z7091 u46 46),(R u65 Z21 65)⟩,⟨Z915,(R (R Z4851 u78 78) u103 103),(R (R Z7764 u30 30) u46 46),Z915⟩,⟨Z1787,(R (R Z5716 u103 103) u106 106),Z1787,Z1787⟩,⟨Z2607,(R Z6537 u30 30),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z202 65),Z4171,(R Z7245 u47 47),(R u65 Z202 65)⟩,⟨Z1105,Z5168,Z1105,Z1105⟩,⟨Z1965,(R Z5808 u124 124),Z1965,Z1965⟩,⟨(R u117 Z2741 117),Z6740,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4520 u103 103),Z7412,(R u65 Z415 65)⟩,⟨Z1224,(R Z5300 u124 124),Z1224,Z1224⟩,⟨(R (R Z2210 u47 47) u171 171),Z6058,(R (R Z2210 u47 47) u171 171),(R (R Z2210 u47 47) u171 171)⟩,⟨Z2901,(R Z6870 u46 46),Z2901,Z2901⟩⟩,⟨⟨Z645,Z4691,(R (R Z7527 u30 30) u46 46),Z645⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5547 u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2347,Z6298,Z2347,Z2347⟩,⟨Z3211,(R Z6973 u95 95),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3692,(R (R Z7128 u30 30) u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R Z4870 u78 78),Z7806,Z970⟩,⟨(R u4 Z1831 4),(R (R Z5740 u103 103) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,(R Z6577 u95 95),Z2649,Z2649⟩⟩,⟨⟨Z248,Z4234,(R (R Z7287 u46 46) u47 47),Z248⟩,⟨Z1125,Z5194,Z1125,Z1125⟩,⟨(R (R Z2003 u47 47) u167 167),Z5834,(R (R Z2003 u47 47) u167 167),(R (R Z2003 u47 47) u167 167)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6772,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z462,(R Z4564 u106 106),Z7439,Z462⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5366 u103 103),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2236,Z6114,Z2236,Z2236⟩,⟨(R u121 Z2934 121),(R Z6897 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4720,(R Z7634 u95 95),(R u15 Z707 15)⟩,⟨(R u96 Z1528 96),Z5573,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2454,(R Z6340 u47 47),Z2454,Z2454⟩,⟨Z3351,Z7009,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3986 u78 78),(R (R Z7167 u46 46) u47 47),(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),(R Z4890 u78 78),(R (R Z7843 u46 46) u47 47),(R u68 Z1010 68)⟩,⟨Z1865,(R Z5763 u106 106),Z1865,Z1865⟩,⟨Z2675,Z6646,Z2675,Z2675⟩⟩,⟨⟨Z304,(R Z4302 u124 124),(R Z7310 u30 30),Z304⟩,⟨Z1156,(R Z5248 u106 106),Z1156,Z1156⟩,⟨Z2072,Z5859,Z2072,Z2072⟩,⟨(R u53 Z2810 53),(R Z6796 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4609 u124 124),Z7462,(R u91 Z535 91)⟩,⟨Z1327,Z5396,Z1327,Z1327⟩,⟨Z2256,Z6170,Z2256,Z2256⟩,⟨(R u57 Z2950 57),Z6919,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4780 u78 78),(R Z7674 u46 46),(R u15 Z767 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5666 u106 106),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2492 128),Z6402,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3417,Z7047,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4035 u78 78),Z7194,(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),(R (R Z5138 u103 103) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,(R (R Z5783 u106 106) u124 124),Z1924,Z1924⟩,⟨(R Z2714 u124 124),Z6716,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4474 u106 106),(R Z7365 u95 95),(R u68 Z361 68)⟩,⟨Z1195,(R (R Z5274 u106 106) u124 124),Z1195,Z1195⟩,⟨(R u121 Z2123 121),(R Z5989 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2875,(R Z6835 u46 46),Z2875,Z2875⟩⟩,⟨⟨(R u68 Z581 68),Z4659,(R (R Z7483 u46 46) u47 47),(R u68 Z581 68)⟩,⟨(R u91 Z1377 91),(R Z5522 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2295,Z6238,Z2295,Z2295⟩,⟨(R u121 Z3036 121),Z6940,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z877,(R Z4821 u78 78),(R (R Z7733 u30 30) u95 95),Z877⟩,⟨Z1724,Z5693,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6469,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3500,Z7066,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R Z7072 u30 30),(R u1 Z8 1)⟩,⟨Z888,(R (R Z4839 u78 78) u106 106),(R (R Z7739 u30 30) u95 95),Z888⟩,⟨Z1736,(R Z5699 u124 124),Z1736,Z1736⟩,⟨(R Z2581 u178 178),(R Z6493 u30 30),(R Z2581 u178 178),(R Z2581 u178 178)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4046 u78 78),(R Z7199 u47 47),(R u68 Z170 68)⟩,⟨Z1070,(R Z5150 u106 106),Z1070,Z1070⟩,⟨(R (R Z1946 u46 46) u166 166),Z5795,(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨(R u53 Z2724 53),Z6725,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4490,(R Z7385 u47 47),(R u68 Z372 68)⟩,⟨(R Z1207 u32 32),Z5284,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2138,Z6006,Z2138,Z2138⟩,⟨(R u128 Z2890 128),(R (R Z6844 u30 30) u46 46),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4671,Z7501,(R u68 Z590 68)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5531,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2322,(R Z6257 u95 95),Z2322,Z2322⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6947,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3637,(R Z7108 u30 30),(R u65 Z26 65)⟩,⟨(R Z941 u27 27),(R (R (R Z4856 u78 78) u103 103) u124 124),(R (R Z7784 u47 47) u95 95),(R Z941 u27 27)⟩,⟨Z1805,(R Z5724 u103 103),Z1805,Z1805⟩,⟨Z2613,(R Z6546 u30 30),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z4187,(R Z7255 u30 30),(R u65 Z213 65)⟩,⟨Z1114,Z5177,Z1114,Z1114⟩,⟨Z1972,Z5818,Z1972,Z1972⟩,⟨(R u117 Z2747 117),Z6746,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4536 u103 103),(R Z7424 u30 30),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z5307 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2220,Z6077,Z2220,Z2220⟩,⟨Z2908,(R Z6879 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R Z650 u78 78),(R Z4698 u124 124),(R Z7542 u46 46),(R Z650 u78 78)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5556 u124 124),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z6310 u30 30),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u128 Z3243 128),Z6986,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3730,(R Z7135 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R Z4876 u78 78),(R Z7820 u47 47),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),(R (R Z5747 u103 103) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2663,(R Z6594 u95 95),Z2663,Z2663⟩⟩,⟨⟨Z264,Z4249,Z7296,Z264⟩,⟨Z1130,Z5204,Z1130,Z1130⟩,⟨Z2038,Z5842,Z2038,Z2038⟩,⟨(R u53 Z2763 53),Z6777,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4579 u106 106) u124 124),(R Z7447 u30 30),(R (R Z488 u78 78) u106 106)⟩,⟨Z1291,(R Z5375 u106 106),Z1291,Z1291⟩,⟨Z2241,(R Z6130 u30 30),Z2241,Z2241⟩,⟨(R u121 Z2939 121),Z6906,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4757 u78 78) u103 103),(R Z7644 u30 30),(R u15 Z716 15)⟩,⟨Z1568,(R Z5581 u124 124),Z1568,Z1568⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6361 u30 30),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3359,Z7020,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4004 u78 78),(R Z7178 u30 30),(R u4 Z153 4)⟩,⟨Z1018,(R Z4897 u78 78),Z1018,Z1018⟩,⟨(R u53 Z1885 53),(R Z5769 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2684,Z6666,Z2684,Z2684⟩⟩,⟨⟨Z334,(R Z4378 u103 103),(R Z7339 u46 46),Z334⟩,⟨Z1167,(R Z5260 u103 103),Z1167,Z1167⟩,⟨(R Z2079 u103 103),(R Z5870 u124 124),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2821 53),(R Z6814 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4626,Z7468,(R u4 Z554 4)⟩,⟨Z1333,Z5403,Z1333,Z1333⟩,⟨Z2266,(R Z6193 u30 30),Z2266,Z2266⟩,⟨(R u57 Z2955 57),Z6926,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4792 u78 78),(R Z7683 u46 46),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z5673,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u128 Z2497 128),Z6426,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3427,Z7053,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3560,(R Z7078 u46 46),(R u1 Z12 1)⟩,⟨Z901,(R Z4843 u78 78),(R (R Z7745 u30 30) u47 47),Z901⟩,⟨Z1761,(R Z5706 u124 124),Z1761,Z1761⟩,⟨Z2598,Z6506,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z174 68),Z4142,(R Z7228 u30 30),(R u68 Z174 68)⟩,⟨Z1082,Z5159,Z1082,Z1082⟩,⟨Z1952,(R Z5799 u124 124),Z1952,Z1952⟩,⟨(R u53 Z2729 53),Z6733,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4498,(R Z7393 u46 46),(R u68 Z379 68)⟩,⟨(R u96 Z1213 96),Z5291,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2159 u46 46) u170 170),Z6022,(R (R Z2159 u46 46) u170 170),(R (R Z2159 u46 46) u170 170)⟩,⟨(R u128 Z2894 128),(R (R Z6852 u46 46) u95 95),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u15 Z603 15),Z4678,(R Z7509 u47 47),(R u15 Z603 15)⟩,⟨Z1394,(R Z5538 u103 103),Z1394,Z1394⟩,⟨Z2330,Z6274,Z2330,Z2330⟩,⟨(R (R Z3074 u64 64) u188 188),(R Z6956 u47 47),(R (R Z3074 u64 64) u188 188),(R (R Z3074 u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R Z7114 u46 46),(R u65 Z30 65)⟩,⟨Z950,(R (R Z4861 u78 78) u106 106),(R (R Z7794 u47 47) u95 95),Z950⟩,⟨(R Z1816 u103 103),(R (R Z5729 u103 103) u124 124),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2636 u179 179),(R (R Z6554 u30 30) u46 46),(R Z2636 u179 179),(R Z2636 u179 179)⟩⟩,⟨⟨Z225,(R Z4212 u103 103),(R (R Z7262 u47 47) u95 95),Z225⟩,⟨Z1118,Z5182,Z1118,Z1118⟩,⟨Z1976,Z5824,Z1976,Z1976⟩,⟨(R u117 Z2751 117),Z6762,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z436,(R (R Z4542 u103 103) u124 124),Z7429,Z436⟩,⟨(R Z1256 u27 27),(R Z5337 u124 124),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2224,(R Z6086 u46 46),Z2224,Z2224⟩,⟨(R u57 Z2926 57),Z6888,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z657,(R Z4709 u124 124),Z7567,Z657⟩,⟨Z1481,(R Z5563 u124 124),Z1481,Z1481⟩,⟨Z2433,Z6326,Z2433,Z2433⟩,⟨(R u128 (R u96 Z3300 96) 128),(R (R Z6997 u30 30) u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3799,(R Z7143 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R Z4882 u78 78),(R Z7830 u47 47),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),(R Z5754 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2668,(R Z6614 u46 46),Z2668,Z2668⟩⟩,⟨⟨Z277,(R Z4274 u106 106),Z7300,Z277⟩,⟨Z1137,(R Z5225 u106 106),Z1137,Z1137⟩,⟨Z2044,(R Z5847 u124 124),Z2044,Z2044⟩,⟨(R u117 Z2785 117),(R Z6783 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z493,(R Z4588 u106 106),(R Z7451 u30 30),Z493⟩,⟨(R (R Z1313 u30 30) u154 154),(R Z5381 u106 106),(R (R Z1313 u30 30) u154 154),(R (R Z1313 u30 30) u154 154)⟩,⟨Z2245,Z6142,Z2245,Z2245⟩,⟨(R u121 Z2943 121),Z6910,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R u15 Z727 15) u47 47) u143 143),(R Z4764 u78 78),(R (R Z7648 u30 30) u46 46),(R (R (R u15 Z727 15) u47 47) u143 143)⟩,⟨(R u96 Z1643 96),(R Z5654 u103 103),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2485,Z6374,Z2485,Z2485⟩,⟨Z3380,(R Z7028 u47 47),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4016 u78 78),Z7183,(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),Z5057,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1893,(R Z5774 u106 106),Z1893,Z1893⟩,⟨Z2692,(R Z6678 u47 47),Z2692,Z2692⟩⟩,⟨⟨(R u4 Z341 4),Z4407,(R (R Z7353 u30 30) u95 95),(R u4 Z341 4)⟩,⟨Z1178,(R (R Z5265 u103 103) u124 124),Z1178,Z1178⟩,⟨Z2083,Z5962,Z2083,Z2083⟩,⟨(R u117 Z2836 117),Z6823,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4646,Z7474,(R u4 Z561 4)⟩,⟨Z1337,Z5408,Z1337,Z1337⟩,⟨Z2275,Z6210,Z2275,Z2275⟩,⟨Z2999,Z6933,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4796 u78 78) u124 124),(R (R Z7694 u30 30) u47 47),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z5679,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2502,Z6450,Z2502,Z2502⟩,⟨Z3471,(R Z7058 u30 30),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3585,(R Z7085 u30 30),(R u1 Z17 1)⟩,⟨Z911,(R Z4848 u78 78),(R (R Z7759 u30 30) u46 46),Z911⟩,⟨Z1765,(R (R Z5712 u103 103) u106 106),Z1765,Z1765⟩,⟨Z2602,(R Z6522 u47 47),Z2602,Z2602⟩⟩,⟨⟨(R u1 Z181 1),(R Z4150 u106 106),(R Z7239 u95 95),(R u1 Z181 1)⟩,⟨(R (R Z1100 u30 30) u150 150),Z5164,(R (R Z1100 u30 30) u150 150),(R (R Z1100 u30 30) u150 150)⟩,⟨Z1961,(R Z5804 u124 124),Z1961,Z1961⟩,⟨(R u117 Z2738 117),Z6737,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4510,(R Z7407 u46 46),(R u1 Z392 1)⟩,⟨Z1221,Z5297,Z1221,Z1221⟩,⟨Z2191,Z6042,Z2191,Z2191⟩,⟨Z2898,(R Z6859 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R u15 Z614 15),(R Z4683 u124 124),Z7520,(R u15 Z614 15)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5544 u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2344,(R Z6284 u47 47),Z2344,Z2344⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6968 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,Z7123,(R u65 Z34 65)⟩,⟨(R u91 Z958 91),(R (R (R Z4865 u78 78) u106 106) u124 124),Z7801,(R u91 Z958 91)⟩,⟨(R u4 Z1825 4),(R (R Z5735 u103 103) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2646,(R Z6561 u30 30),Z2646,Z2646⟩⟩,⟨⟨Z238,Z4227,(R Z7275 u47 47),Z238⟩,⟨Z1122,(R Z5187 u124 124),Z1122,Z1122⟩,⟨(R Z2000 u167 167),(R Z5829 u124 124),(R Z2000 u167 167),(R Z2000 u167 167)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6768,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z453,(R Z4561 u106 106),(R Z7434 u30 30),Z453⟩,⟨(R u121 Z1271 121),Z5359,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,Z6102,Z2233,Z2233⟩,⟨(R u121 Z2931 121),Z6894,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4717,Z7586,(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1498,(R Z5569 u124 124),Z1498,Z1498⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6334 u46 46),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3319,(R (R Z7005 u46 46) u95 95),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3866,(R Z7160 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4886 u78 78) u124 124),(R (R Z7837 u46 46) u47 47),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),(R (R Z5758 u106 106) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2672,Z6634,Z2672,Z2672⟩⟩,⟨⟨(R u15 Z289 15),Z4294,(R Z7304 u47 47),(R u15 Z289 15)⟩,⟨(R Z1152 u151 151),(R Z5232 u124 124),(R Z1152 u151 151),(R Z1152 u151 151)⟩,⟨Z2056,(R Z5854 u124 124),Z2056,Z2056⟩,⟨(R u53 Z2807 53),(R Z6789 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u91 Z522 91),Z4606,(R (R Z7458 u47 47) u95 95),(R u91 Z522 91)⟩,⟨Z1320,Z5389,Z1320,Z1320⟩,⟨Z2253,(R Z6154 u46 46),Z2253,Z2253⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z6914 u47 47),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4773 u78 78) u103 103),(R (R Z7657 u47 47) u95 95),(R u15 Z760 15)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5663 u106 106),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2489,(R Z6386 u46 46),Z2489,Z2489⟩,⟨Z3390,Z7038,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4028 u78 78),Z7191,(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),Z5081,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),(R Z5779 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2699,(R Z6694 u46 46),Z2699,Z2699⟩⟩,⟨⟨(R u4 Z351 4),Z4419,(R (R Z7359 u30 30) u47 47),(R u4 Z351 4)⟩,⟨Z1182,(R Z5270 u106 106),Z1182,Z1182⟩,⟨(R u57 Z2093 57),Z5978,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2857 u103 103),Z6827,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u68 Z574 68),Z4652,(R Z7479 u46 46),(R u68 Z574 68)⟩,⟨(R u91 Z1370 91),Z5414,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6224 u47 47),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3010 57),(R Z6937 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z869,(R (R Z4816 u78 78) u106 106),(R Z7720 u47 47),Z869⟩,⟨Z1712,Z5689,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6458 u95 95),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3493,Z7063,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7096,(R u65 Z22 65)⟩,⟨Z916,(R (R Z4852 u78 78) u103 103),(R (R Z7766 u30 30) u47 47),Z916⟩,⟨Z1788,(R Z5718 u103 103),Z1788,Z1788⟩,⟨Z2608,(R Z6538 u30 30),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z206 65),Z4174,(R (R Z7248 u30 30) u95 95),(R u65 Z206 65)⟩,⟨Z1107,Z5171,Z1107,Z1107⟩,⟨Z1966,Z5810,Z1966,Z1966⟩,⟨(R u117 Z2742 117),Z6742,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4526 u103 103),(R Z7419 u46 46),(R u65 Z418 65)⟩,⟨(R u96 Z1226 96),Z5302,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2212 u47 47) u171 171),(R Z6061 u30 30),(R (R Z2212 u47 47) u171 171),(R (R Z2212 u47 47) u171 171)⟩,⟨(R u128 Z2902 128),(R Z6871 u47 47),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4692,(R (R Z7528 u30 30) u47 47),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5548 u106 106) u124 124),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2376,Z6302,Z2376,Z2376⟩,⟨(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191),Z6976,(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3696,(R Z7131 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R Z4871 u78 78),(R Z7808 u46 46),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),(R Z5742 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2658,(R Z6578 u95 95),Z2658,Z2658⟩⟩,⟨⟨Z249,Z4237,(R Z7290 u47 47),Z249⟩,⟨Z1126,(R Z5197 u103 103),Z1126,Z1126⟩,⟨Z2030,(R Z5836 u124 124),Z2030,Z2030⟩,⟨(R u53 Z2759 53),Z6773,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z464,(R Z4570 u106 106),(R Z7440 u46 46),Z464⟩,⟨(R u121 Z1279 121),(R Z5369 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,Z6118,Z2237,Z2237⟩,⟨(R u121 Z2935 121),(R Z6898 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4725 u124 124),(R Z7639 u46 46),(R u15 Z708 15)⟩,⟨Z1531,(R Z5574 u124 124),Z1531,Z1531⟩,⟨Z2472,Z6342,Z2472,Z2472⟩,⟨Z3352,(R Z7013 u47 47),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3987 u78 78),(R Z7168 u46 46),(R u4 Z146 4)⟩,⟨(R u68 Z1012 68),(R (R Z4891 u78 78) u124 124),(R Z7844 u46 46),(R u68 Z1012 68)⟩,⟨Z1871,(R Z5764 u106 106),Z1871,Z1871⟩,⟨Z2677,Z6653,Z2677,Z2677⟩⟩,⟨⟨(R Z328 u79 79),(R Z4303 u124 124),(R Z7323 u95 95),(R Z328 u79 79)⟩,⟨Z1158,Z5251,Z1158,Z1158⟩,⟨Z2073,(R Z5861 u124 124),Z2073,Z2073⟩,⟨(R u53 Z2817 53),Z6798,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4610 u124 124),Z7463,(R Z541 u79 79)⟩,⟨Z1328,Z5398,Z1328,Z1328⟩,⟨Z2258,Z6174,Z2258,Z2258⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6920,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z773,(R (R Z4781 u78 78) u124 124),(R Z7675 u47 47),Z773⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5667 u106 106),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2493,(R Z6409 u30 30),Z2493,Z2493⟩,⟨Z3418,Z7048,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4036 u78 78),Z7195,(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),(R Z5142 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,(R Z5785 u106 106),Z1931,Z1931⟩,⟨Z2715,Z6718,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z365 68),Z4478,(R (R Z7366 u46 46) u95 95),(R u68 Z365 68)⟩,⟨Z1198,(R Z5276 u106 106),Z1198,Z1198⟩,⟨(R u121 Z2125 121),(R Z5990 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2878,(R Z6836 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z583 68),(R Z4661 u124 124),(R Z7484 u46 46),(R u68 Z583 68)⟩,⟨(R u91 Z1381 91),Z5524,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),Z6246,(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,⟨(R u121 Z3037 121),Z6941,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z879,(R Z4822 u78 78),(R (R Z7735 u30 30) u95 95),Z879⟩,⟨Z1726,Z5694,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6470,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3505,Z7068,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3548,(R Z7073 u95 95),(R u1 Z9 1)⟩,⟨Z890,(R Z4840 u78 78),(R Z7742 u30 30),Z890⟩,⟨Z1738,Z5701,Z1738,Z1738⟩,⟨(R Z2582 u178 178),(R Z6494 u30 30),(R Z2582 u178 178),(R Z2582 u178 178)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4047 u78 78),Z7200,(R u68 Z171 68)⟩,⟨Z1076,(R (R Z5154 u106 106) u124 124),Z1076,Z1076⟩,⟨(R (R Z1948 u46 46) u166 166),Z5796,(R (R Z1948 u46 46) u166 166),(R (R Z1948 u46 46) u166 166)⟩,⟨(R u53 Z2725 53),Z6726,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4491,(R Z7388 u46 46),(R u68 Z373 68)⟩,⟨(R Z1208 u32 32),Z5285,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2140,Z6010,Z2140,Z2140⟩,⟨Z2891,(R (R Z6845 u30 30) u47 47),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z592 68),Z4672,(R Z7502 u30 30),(R u68 Z592 68)⟩,⟨(R u91 Z1391 91),(R (R Z5532 u103 103) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2323,Z6262,Z2323,Z2323⟩,⟨Z3060,(R Z6949 u30 30),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R Z7109 u95 95),(R u65 Z27 65)⟩,⟨(R Z942 u27 27),(R (R Z4858 u78 78) u103 103),(R (R Z7787 u46 46) u95 95),(R Z942 u27 27)⟩,⟨(R Z1813 u103 103),(R Z5725 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2623,(R Z6549 u30 30),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z214 65),Z4190,(R Z7259 u95 95),(R u65 Z214 65)⟩,⟨Z1115,Z5178,Z1115,Z1115⟩,⟨Z1973,Z5819,Z1973,Z1973⟩,⟨(R u117 Z2748 117),(R Z6754 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4538 u103 103),(R Z7425 u95 95),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),Z5309,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2221,Z6078,Z2221,Z2221⟩,⟨(R u57 Z2920 57),Z6885,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4705,(R Z7553 u46 46),(R Z651 u79 79)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5558,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z6314 u95 95),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u128 Z3245 128),(R Z6989 u47 47),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7139 u95 95),Z88⟩,⟨(R u4 Z984 4),(R Z4878 u78 78),(R Z7823 u46 46),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),(R Z5749 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2665,Z6602,Z2665,Z2665⟩⟩,⟨⟨Z270,Z4250,(R Z7297 u30 30),Z270⟩,⟨Z1132,(R Z5205 u124 124),Z1132,Z1132⟩,⟨Z2039,Z5843,Z2039,Z2039⟩,⟨(R u117 Z2780 117),Z6780,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4585 u106 106),(R Z7448 u30 30),(R Z490 u106 106)⟩,⟨Z1302,(R Z5376 u106 106),Z1302,Z1302⟩,⟨Z2242,(R Z6134 u95 95),Z2242,Z2242⟩,⟨(R u121 Z2940 121),(R Z6907 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4758 u78 78) u106 106),(R Z7645 u30 30),(R u15 Z717 15)⟩,⟨(R u15 Z1569 15),Z5583,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2481,(R Z6362 u30 30),Z2481,Z2481⟩,⟨Z3373,(R Z7023 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4007 u78 78) u103 103),(R Z7179 u95 95),(R u4 Z154 4)⟩,⟨Z1023,(R (R Z4898 u78 78) u124 124),Z1023,Z1023⟩,⟨(R u53 Z1887 53),(R Z5770 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2689,(R Z6673 u46 46),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z335 4),Z4387,(R Z7343 u30 30),(R u4 Z335 4)⟩,⟨Z1174,(R Z5261 u103 103),Z1174,Z1174⟩,⟨(R Z2080 u103 103),(R Z5914 u30 30),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u53 Z2822 53),(R Z6819 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4634,(R Z7470 u46 46),(R u4 Z555 4)⟩,⟨Z1334,Z5404,Z1334,Z1334⟩,⟨Z2267,(R Z6194 u30 30),Z2267,Z2267⟩,⟨(R u57 Z2956 57),Z6927,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4793 u78 78),(R (R Z7688 u30 30) u95 95),(R u1 Z819 1)⟩,⟨(R u65 Z1689 65),Z5675,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,Z6430,Z2498,Z2498⟩,⟨Z3428,Z7055,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3581,(R Z7079 u47 47),(R u1 Z14 1)⟩,⟨Z903,(R Z4844 u78 78),(R (R Z7750 u30 30) u46 46),Z903⟩,⟨(R Z1762 u106 106),(R (R Z5708 u103 103) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2599,Z6510,Z2599,Z2599⟩⟩,⟨⟨Z175,Z4143,(R Z7229 u95 95),Z175⟩,⟨Z1088,Z5160,Z1088,Z1088⟩,⟨Z1954,Z5801,Z1954,Z1954⟩,⟨(R u53 Z2735 53),Z6734,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z384,Z4499,Z7399,Z384⟩,⟨(R u96 Z1216 96),Z5293,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R Z2161 u46 46) u170 170),Z6030,(R (R Z2161 u46 46) u170 170),(R (R Z2161 u46 46) u170 170)⟩,⟨Z2895,(R (R Z6853 u47 47) u95 95),Z2895,Z2895⟩⟩,⟨⟨Z609,Z4679,Z7510,Z609⟩,⟨Z1410,(R (R Z5539 u103 103) u124 124),Z1410,Z1410⟩,⟨Z2334,(R Z6278 u46 46),Z2334,Z2334⟩,⟨(R (R Z3075 u64 64) u188 188),(R Z6961 u30 30),(R (R Z3075 u64 64) u188 188),(R (R Z3075 u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R Z7115 u47 47),(R u65 Z31 65)⟩,⟨(R u91 Z952 91),(R (R Z4862 u78 78) u106 106),Z7797,(R u91 Z952 91)⟩,⟨(R Z1817 u103 103),(R Z5731 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2637 u179 179),(R (R Z6556 u30 30) u46 46),(R Z2637 u179 179),(R Z2637 u179 179)⟩⟩,⟨⟨Z228,(R Z4214 u106 106),(R Z7263 u95 95),Z228⟩,⟨Z1119,Z5183,Z1119,Z1119⟩,⟨Z1978,(R Z5825 u124 124),Z1978,Z1978⟩,⟨(R u117 Z2752 117),Z6764,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z440,(R Z4550 u103 103),(R Z7430 u46 46),Z440⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5339,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2225,(R Z6088 u46 46),Z2225,Z2225⟩,⟨(R u57 Z2928 57),Z6889,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z663,(R Z4710 u124 124),(R Z7568 u30 30),Z663⟩,⟨(R Z1495 u95 95),Z5565,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2439,Z6329,Z2439,Z2439⟩,⟨(R u128 (R u96 Z3310 96) 128),(R (R Z6998 u30 30) u47 47),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3800,Z7146,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R Z4883 u78 78),(R Z7833 u46 46),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),(R Z5755 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2669,(R Z6618 u47 47),Z2669,Z2669⟩⟩,⟨⟨(R Z279 u78 78),Z4278,Z7301,(R Z279 u78 78)⟩,⟨Z1143,Z5228,Z1143,Z1143⟩,⟨Z2052,Z5849,Z2052,Z2052⟩,⟨(R u117 Z2786 117),(R Z6784 u95 95),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4595,(R Z7455 u95 95),(R u15 Z500 15)⟩,⟨(R (R Z1314 u30 30) u154 154),Z5383,(R (R Z1314 u30 30) u154 154),(R (R Z1314 u30 30) u154 154)⟩,⟨Z2248,Z6146,Z2248,Z2248⟩,⟨(R u121 Z2944 121),Z6911,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u47 47) u143 143),(R (R Z4765 u78 78) u124 124),(R (R Z7649 u30 30) u47 47),(R (R (R u15 Z729 15) u47 47) u143 143)⟩,⟨(R u96 Z1644 96),(R Z5656 u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u128 Z2486 128),Z6377,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3382,(R (R Z7031 u46 46) u47 47),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4021 u78 78),(R Z7184 u46 46),(R u4 Z158 4)⟩,⟨(R u53 Z1041 53),(R Z5070 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1903 117),(R Z5775 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2693,Z6682,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z345 4),(R Z4410 u124 124),(R Z7356 u30 30),(R u4 Z345 4)⟩,⟨(R Z1179 u95 95),(R Z5267 u103 103),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u57 Z2086 57),Z5966,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2843 117),Z6824,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4647,(R Z7475 u46 46),(R u4 Z563 4)⟩,⟨Z1338,(R Z5409 u124 124),Z1338,Z1338⟩,⟨(R (R Z2289 u106 106) u124 124),Z6214,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3000 57),Z6934,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4798 u78 78),(R Z7700 u95 95),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z5683,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R Z6453 u30 30),Z2507,Z2507⟩,⟨Z3488,(R Z7059 u95 95),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3586,(R Z7086 u95 95),(R u1 Z18 1)⟩,⟨Z913,(R (R (R Z4849 u78 78) u103 103) u106 106),(R (R Z7760 u30 30) u47 47),Z913⟩,⟨Z1771,(R (R Z5713 u103 103) u106 106),Z1771,Z1771⟩,⟨Z2605,Z6526,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z182 1),Z4167,Z7242,(R u1 Z182 1)⟩,⟨(R (R Z1101 u30 30) u150 150),Z5165,(R (R Z1101 u30 30) u150 150),(R (R Z1101 u30 30) u150 150)⟩,⟨Z1962,Z5806,Z1962,Z1962⟩,⟨(R u117 Z2739 117),(R Z6738 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4514 u103 103) u106 106),(R Z7408 u47 47),(R u1 Z398 1)⟩,⟨(R u96 Z1222 96),Z5298,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2193,Z6046,Z2193,Z2193⟩,⟨(R u128 Z2899 128),Z6861,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u15 Z615 15),Z4689,(R (R Z7522 u30 30) u95 95),(R u15 Z615 15)⟩,⟨(R Z1420 u32 32),(R Z5545 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2345,Z6286,Z2345,Z2345⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6971,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3690,(R Z7124 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z961 91),(R (R Z4867 u78 78) u106 106),Z7803,(R u91 Z961 91)⟩,⟨(R u4 Z1827 4),(R Z5737 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2647,(R Z6562 u30 30),Z2647,Z2647⟩⟩,⟨⟨Z242,Z4230,(R Z7279 u46 46),Z242⟩,⟨Z1123,Z5189,Z1123,Z1123⟩,⟨(R (R Z2001 u47 47) u167 167),Z5831,(R (R Z2001 u47 47) u167 167),(R (R Z2001 u47 47) u167 167)⟩,⟨(R u53 Z2756 53),(R Z6769 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z459,(R Z4562 u106 106),(R Z7435 u95 95),Z459⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5360 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2234,Z6106,Z2234,Z2234⟩,⟨(R u121 Z2932 121),Z6895,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4718,(R (R Z7602 u47 47) u95 95),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1499 u95 95),Z5571,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6336 u46 46),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3321,(R (R Z7006 u47 47) u95 95),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3868,(R Z7163 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4888 u78 78),(R Z7838 u46 46),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),(R Z5760 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2673,(R Z6638 u46 46),Z2673,Z2673⟩⟩,⟨⟨(R u15 Z290 15),Z4298,Z7305,(R u15 Z290 15)⟩,⟨(R Z1153 u151 151),Z5234,(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨Z2068,Z5856,Z2068,Z2068⟩,⟨(R u53 Z2808 53),(R Z6790 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z523,Z4607,(R Z7459 u95 95),Z523⟩,⟨Z1325,Z5390,Z1325,Z1325⟩,⟨Z2254,(R Z6158 u47 47),Z2254,Z2254⟩,⟨(R u57 Z2948 57),Z6915,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4774 u78 78) u106 106),Z7661,(R u15 Z762 15)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5664 u106 106),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u128 Z2490 128),(R Z6390 u47 47),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3412,Z7042,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4032 u78 78),(R Z7192 u30 30),(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),(R Z5085 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),(R (R Z5780 u106 106) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2704,(R Z6702 u47 47),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z352 4),(R Z4470 u103 103),(R Z7360 u30 30),(R u4 Z352 4)⟩,⟨Z1186,(R Z5271 u106 106),Z1186,Z1186⟩,⟨(R u57 Z2095 57),Z5982,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2859,(R Z6829 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z577 68),Z4657,(R Z7480 u47 47),(R u68 Z577 68)⟩,⟨(R u91 Z1375 91),(R Z5416 u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2293 u124 124),Z6226,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3011 57),Z6938,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z871,(R Z4818 u78 78),(R Z7724 u47 47),Z871⟩,⟨Z1720,(R Z5690 u124 124),Z1720,Z1720⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6462,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3495,(R Z7064 u46 46),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R Z7098 u95 95),(R u65 Z23 65)⟩,⟨Z917,(R (R Z4853 u78 78) u103 103),(R (R Z7778 u46 46) u95 95),Z917⟩,⟨Z1789,(R Z5719 u103 103),Z1789,Z1789⟩,⟨Z2609,(R Z6541 u30 30),Z2609,Z2609⟩⟩,⟨⟨(R u65 Z207 65),Z4175,(R Z7252 u30 30),(R u65 Z207 65)⟩,⟨Z1108,Z5172,Z1108,Z1108⟩,⟨Z1968,(R Z5811 u124 124),Z1968,Z1968⟩,⟨(R u117 Z2743 117),Z6743,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4528 u103 103),(R Z7420 u47 47),(R u65 Z421 65)⟩,⟨(R u96 Z1228 96),Z5303,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2215 u47 47) u171 171),(R Z6062 u30 30),(R (R Z2215 u47 47) u171 171),(R (R Z2215 u47 47) u171 171)⟩,⟨(R u128 Z2903 128),(R Z6874 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4694,(R Z7533 u95 95),(R (R Z647 u78 78) u79 79)⟩,⟨Z1447,(R Z5550 u106 106),Z1447,Z1447⟩,⟨(R (R Z2396 u78 78) u106 106),Z6304,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z6979 u47 47),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3725,(R Z7132 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),(R Z4872 u78 78),Z7810,(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),(R Z5743 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2659,(R Z6581 u95 95),Z2659,Z2659⟩⟩,⟨⟨Z250,Z4238,Z7293,Z250⟩,⟨Z1127,(R Z5198 u106 106),Z1127,Z1127⟩,⟨Z2032,Z5838,Z2032,Z2032⟩,⟨(R u53 Z2760 53),Z6774,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z466,(R Z4574 u106 106),(R Z7441 u47 47),Z466⟩,⟨(R u121 Z1280 121),(R (R Z5370 u103 103) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,Z6122,Z2238,Z2238⟩,⟨(R u121 Z2936 121),Z6901,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4726 u124 124),(R Z7640 u47 47),(R u15 Z710 15)⟩,⟨(R u96 Z1537 96),Z5576,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),Z6350,(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3353,Z7017,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3988 u78 78),(R Z7170 u47 47),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),(R Z4893 u78 78),(R (R Z7849 u46 46) u47 47),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),(R (R Z5765 u106 106) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2679,Z6654,Z2679,Z2679⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4304 u124 124),(R Z7333 u30 30),(R (R Z329 u79 79) u103 103)⟩,⟨Z1161,(R Z5255 u124 124),Z1161,Z1161⟩,⟨Z2076,(R Z5863 u124 124),Z2076,Z2076⟩,⟨(R u53 Z2818 53),(R Z6802 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z546,(R Z4612 u124 124),(R Z7464 u46 46),Z546⟩,⟨Z1329,Z5399,Z1329,Z1329⟩,⟨Z2259,Z6178,Z2259,Z2259⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z6922 u30 30),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4783 u78 78),(R Z7678 u46 46),(R Z784 u32 32)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5668 u106 106),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2494 128),(R Z6414 u95 95),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3420,(R Z7049 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4039 u78 78) u124 124),Z7196,(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),(R (R Z5145 u103 103) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,(R (R Z5787 u106 106) u124 124),Z1937,Z1937⟩,⟨(R Z2716 u124 124),Z6719,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z366 68),Z4480,(R (R Z7367 u47 47) u95 95),(R u68 Z366 68)⟩,⟨(R Z1203 u32 32),Z5278,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),(R Z5994 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2880 u64 64) u184 184),(R (R Z6839 u30 30) u95 95),(R (R Z2880 u64 64) u184 184),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4662 u124 124),(R Z7486 u47 47),(R u68 Z586 68)⟩,⟨(R u91 Z1387 91),Z5525,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),Z6250,(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6942 u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z882,(R (R Z4823 u78 78) u124 124),(R (R Z7736 u30 30) u95 95),Z882⟩,⟨Z1729,(R Z5695 u124 124),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6474,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3506,Z7069,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3550,Z7076,(R u1 Z10 1)⟩,⟨Z895,(R Z4841 u78 78),(R Z7743 u30 30),Z895⟩,⟨Z1744,(R Z5702 u124 124),Z1744,Z1744⟩,⟨(R Z2585 u178 178),(R Z6498 u95 95),(R Z2585 u178 178),(R Z2585 u178 178)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4048 u78 78),(R Z7212 u47 47),(R u68 Z172 68)⟩,⟨Z1077,(R Z5156 u106 106),Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u166 166),Z5797,(R (R Z1949 u46 46) u166 166),(R (R Z1949 u46 46) u166 166)⟩,⟨(R u53 Z2726 53),(R Z6727 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4494,(R Z7389 u47 47),(R u68 Z377 68)⟩,⟨(R u96 Z1210 96),Z5288,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2151,(R Z6014 u46 46),Z2151,Z2151⟩,⟨Z2892,(R Z6846 u30 30),Z2892,Z2892⟩⟩,⟨⟨Z599,Z4674,(R Z7503 u95 95),Z599⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5535 u103 103),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2325,Z6266,Z2325,Z2325⟩,⟨Z3072,Z6952,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,Z7110,(R u65 Z28 65)⟩,⟨(R Z943 u27 27),(R (R Z4859 u78 78) u106 106),(R (R Z7788 u47 47) u95 95),(R Z943 u27 27)⟩,⟨(R Z1814 u103 103),(R Z5726 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2634 u179 179),(R Z6550 u30 30),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u65 Z218 65),Z4206,(R Z7260 u95 95),(R u65 Z218 65)⟩,⟨Z1116,Z5179,Z1116,Z1116⟩,⟨Z1974,(R Z5820 u124 124),Z1974,Z1974⟩,⟨(R u117 Z2749 117),(R Z6760 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4539 u103 103),Z7426,(R u65 Z430 65)⟩,⟨(R u57 Z1253 57),(R Z5311 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2222,Z6082,Z2222,Z2222⟩,⟨(R u57 Z2921 57),Z6886,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z653,Z4706,(R Z7558 u47 47),Z653⟩,⟨(R (R Z1473 u61 61) u157 157),Z5559,(R (R Z1473 u61 61) u157 157),(R (R Z1473 u61 61) u157 157)⟩,⟨Z2428,Z6318,Z2428,Z2428⟩,⟨(R Z3263 u95 95),(R (R Z6992 u30 30) u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3794,(R (R Z7141 u46 46) u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R Z4879 u78 78),(R Z7824 u47 47),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),(R (R Z5751 u103 103) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,Z6606,Z2666,Z2666⟩⟩,⟨⟨(R Z275 u78 78),Z4251,(R Z7298 u95 95),(R Z275 u78 78)⟩,⟨Z1134,Z5207,Z1134,Z1134⟩,⟨Z2040,(R Z5844 u124 124),Z2040,Z2040⟩,⟨(R u117 Z2782 117),Z6781,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4586 u106 106),(R (R Z7449 u30 30) u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1310 u30 30) u154 154),(R Z5378 u106 106),(R (R Z1310 u30 30) u154 154),(R (R Z1310 u30 30) u154 154)⟩,⟨Z2243,Z6138,Z2243,Z2243⟩,⟨(R u121 Z2941 121),(R Z6908 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4759 u78 78),(R Z7646 u30 30),(R u15 Z719 15)⟩,⟨(R u15 Z1573 15),(R Z5585 u124 124),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u128 Z2483 128),(R Z6366 u95 95),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3375,(R Z7024 u47 47),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4008 u78 78) u103 103),Z7180,(R u4 Z155 4)⟩,⟨(R u53 Z1027 53),(R Z4900 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1888 53),(R (R Z5771 u106 106) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2690,(R Z6674 u46 46),Z2690,Z2690⟩⟩,⟨⟨(R u4 Z339 4),Z4392,Z7348,(R u4 Z339 4)⟩,⟨(R Z1176 u95 95),(R Z5263 u103 103),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2081 u103 103),Z5954,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2833 117),(R Z6820 u95 95),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4638 u124 124),(R Z7471 u47 47),(R u4 Z557 4)⟩,⟨Z1335,(R Z5405 u124 124),Z1335,Z1335⟩,⟨Z2268,Z6202,Z2268,Z2268⟩,⟨(R u121 Z2981 121),(R Z6928 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4794 u78 78),(R Z7692 u30 30),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z5676,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2499 128),(R Z6434 u46 46),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3430,Z7056,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3582,Z7080,(R u1 Z15 1)⟩,⟨Z905,(R Z4845 u78 78),(R (R Z7755 u30 30) u46 46),Z905⟩,⟨(R Z1763 u106 106),(R (R Z5709 u103 103) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2600,Z6514,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z176 1),(R Z4146 u103 103),(R Z7234 u46 46),(R u1 Z176 1)⟩,⟨Z1095,Z5161,Z1095,Z1095⟩,⟨Z1957,Z5802,Z1957,Z1957⟩,⟨(R (R (R u53 Z2736 53) u61 61) u181 181),Z6735,(R (R (R u53 Z2736 53) u61 61) u181 181),(R (R (R u53 Z2736 53) u61 61) u181 181)⟩⟩,⟨⟨Z387,Z4500,Z7400,Z387⟩,⟨(R u96 Z1217 96),Z5294,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2162 u46 46) u170 170),Z6034,(R (R Z2162 u46 46) u170 170),(R (R Z2162 u46 46) u170 170)⟩,⟨(R u128 Z2896 128),(R Z6854 u95 95),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u15 Z611 15),Z4680,(R Z7512 u30 30),(R u15 Z611 15)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5541 u103 103),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2336,(R Z6280 u46 46),Z2336,Z2336⟩,⟨(R Z3076 u188 188),Z6964,(R Z3076 u188 188),(R Z3076 u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,Z7116,(R u65 Z32 65)⟩,⟨(R u91 Z954 91),(R (R Z4863 u78 78) u106 106),Z7798,(R u91 Z954 91)⟩,⟨Z1818,(R Z5733 u103 103),Z1818,Z1818⟩,⟨(R Z2639 u179 179),(R (R Z6557 u30 30) u47 47),(R Z2639 u179 179),(R Z2639 u179 179)⟩⟩,⟨⟨Z230,Z4217,(R Z7269 u47 47),Z230⟩,⟨Z1120,(R Z5184 u124 124),Z1120,Z1120⟩,⟨Z1984,Z5827,Z1984,Z1984⟩,⟨Z2753,Z6766,Z2753,Z2753⟩⟩,⟨⟨Z447,(R Z4551 u103 103),(R Z7431 u47 47),Z447⟩,⟨(R u121 Z1268 121),(R Z5352 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2228,(R Z6090 u47 47),Z2228,Z2228⟩,⟨(R (R (R u57 Z2929 57) u61 61) u185 185),(R Z6891 u30 30),(R (R (R u57 Z2929 57) u61 61) u185 185),(R (R (R u57 Z2929 57) u61 61) u185 185)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4711 u124 124),(R Z7575 u47 47),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1496 u95 95),Z5567,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6330,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R Z7003 u95 95),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3823,(R Z7154 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z4884 u78 78),(R Z7834 u47 47),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R Z5756 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2670,Z6622,Z2670,Z2670⟩⟩,⟨⟨(R Z280 u78 78),Z4282,Z7302,(R Z280 u78 78)⟩,⟨Z1146,Z5229,Z1146,Z1146⟩,⟨Z2053,(R Z5851 u124 124),Z2053,Z2053⟩,⟨(R u117 Z2789 117),Z6787,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u15 Z506 15),Z4600,(R Z7456 u95 95),(R u15 Z506 15)⟩,⟨Z1316,Z5385,Z1316,Z1316⟩,⟨Z2250,Z6150,Z2250,Z2250⟩,⟨(R u121 Z2945 121),Z6912,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z758,(R Z4767 u78 78),(R Z7650 u30 30),Z758⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5660 u103 103) u124 124),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2487,Z6378,Z2487,Z2487⟩,⟨Z3384,(R Z7032 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4024 u78 78),(R Z7185 u47 47),(R u68 Z160 68)⟩,⟨Z1044,Z5072,Z1044,Z1044⟩,⟨(R u117 Z1905 117),(R (R Z5776 u106 106) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2696,(R (R Z6690 u46 46) u47 47),Z2696,Z2696⟩⟩,⟨⟨(R u4 Z346 4),Z4417,(R Z7357 u30 30),(R u4 Z346 4)⟩,⟨(R Z1180 u95 95),(R Z5268 u106 106),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u57 Z2089 57),Z5970,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2845 117),(R Z6825 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4648,(R Z7476 u47 47),(R u4 Z564 4)⟩,⟨Z1339,Z5411,Z1339,Z1339⟩,⟨(R Z2290 u106 106),(R Z6218 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3001 57),Z6935,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z859,(R Z4814 u78 78),(R (R Z7702 u47 47) u95 95),Z859⟩,⟨(R u65 Z1703 65),(R Z5684 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6454 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3489,Z7061,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3587,Z7087,(R u65 Z20 65)⟩,⟨Z914,(R (R Z4850 u78 78) u103 103),(R (R (R Z7763 u30 30) u46 46) u47 47),Z914⟩,⟨Z1782,(R (R (R Z5714 u103 103) u106 106) u124 124),Z1782,Z1782⟩,⟨Z2606,(R (R Z6533 u30 30) u95 95),Z2606,Z2606⟩⟩,⟨⟨(R u1 Z186 1),Z4170,Z7243,(R u1 Z186 1)⟩,⟨Z1103,Z5166,Z1103,Z1103⟩,⟨Z1963,Z5807,Z1963,Z1963⟩,⟨(R u117 Z2740 117),(R Z6739 u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4516 u103 103) u106 106),Z7411,(R u1 Z404 1)⟩,⟨(R u96 Z1223 96),Z5299,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2198,Z6054,Z2198,Z2198⟩,⟨(R u128 Z2900 128),(R Z6865 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z644,Z4690,(R Z7526 u30 30),Z644⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5546 u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2346,Z6294,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6972 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3691,(R Z7125 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z966,(R Z4869 u78 78),(R Z7805 u47 47),Z966⟩,⟨(R u4 Z1828 4),(R Z5738 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2648,(R Z6570 u95 95),Z2648,Z2648⟩⟩,⟨⟨Z244,Z4231,(R Z7280 u47 47),Z244⟩,⟨Z1124,(R Z5191 u124 124),Z1124,Z1124⟩,⟨(R (R Z2002 u47 47) u167 167),(R Z5832 u124 124),(R (R Z2002 u47 47) u167 167),(R (R Z2002 u47 47) u167 167)⟩,⟨(R u53 Z2757 53),(R Z6770 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z461,(R Z4563 u106 106),Z7438,Z461⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5362,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2235,Z6110,Z2235,Z2235⟩,⟨(R u121 Z2933 121),Z6896,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4719,(R Z7633 u30 30),(R u15 Z706 15)⟩,⟨(R u96 Z1527 96),Z5572,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6338 u47 47),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3325,(R Z7007 u95 95),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3984 u78 78),(R Z7164 u47 47),(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R Z4889 u78 78),(R Z7840 u47 47),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),(R Z5761 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2674,(R Z6642 u47 47),Z2674,Z2674⟩⟩,⟨⟨(R u15 Z301 15),(R Z4301 u124 124),Z7309,(R u15 Z301 15)⟩,⟨(R Z1155 u151 151),(R Z5247 u103 103),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨Z2070,(R Z5857 u124 124),Z2070,Z2070⟩,⟨(R u53 Z2809 53),Z6791,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u91 Z529 91),Z4608,Z7461,(R u91 Z529 91)⟩,⟨Z1326,(R Z5394 u124 124),Z1326,Z1326⟩,⟨Z2255,Z6162,Z2255,Z2255⟩,⟨(R u57 Z2949 57),Z6917,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4777 u78 78),Z7673,(R u15 Z765 15)⟩,⟨(R u96 Z1649 96),(R Z5665 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2491,Z6394,Z2491,Z2491⟩,⟨Z3413,(R Z7043 u30 30),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4033 u78 78),(R Z7193 u95 95),(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),Z5087,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1919 u103 103),(R Z5782 u106 106),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2713 u124 124),Z6715,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4472 u103 103),(R Z7364 u95 95),(R u4 Z353 4)⟩,⟨Z1189,(R Z5273 u106 106),Z1189,Z1189⟩,⟨(R u121 Z2121 121),Z5986,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2869,Z6831,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z580 68),Z4658,Z7481,(R u68 Z580 68)⟩,⟨(R u91 Z1376 91),(R Z5521 u103 103),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6234,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z3013 57),Z6939,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z875,(R Z4819 u78 78),(R Z7730 u47 47),Z875⟩,⟨Z1723,Z5692,Z1723,Z1723⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6466,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3498,(R Z7065 u47 47),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R Z7103 u46 46),(R u65 Z24 65)⟩,⟨(R Z938 u27 27),(R (R Z4854 u78 78) u103 103),(R (R Z7779 u47 47) u95 95),(R Z938 u27 27)⟩,⟨Z1790,(R Z5720 u103 103),Z1790,Z1790⟩,⟨Z2610,(R Z6542 u30 30),Z2610,Z2610⟩⟩,⟨⟨(R u65 Z208 65),(R Z4178 u124 124),(R (R Z7253 u30 30) u46 46),(R u65 Z208 65)⟩,⟨Z1110,Z5173,Z1110,Z1110⟩,⟨Z1970,Z5813,Z1970,Z1970⟩,⟨(R u117 Z2744 117),(R Z6744 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4530 u103 103),Z7421,(R u65 Z422 65)⟩,⟨Z1231,(R Z5304 u124 124),Z1231,Z1231⟩,⟨Z2217,(R Z6066 u95 95),Z2217,Z2217⟩,⟨Z2904,(R Z6875 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4695,(R (R Z7536 u47 47) u95 95),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5552,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z6306,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191),(R Z6983 u95 95),(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3726,(R (R Z7133 u30 30) u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4873 u78 78) u124 124),(R (R Z7812 u46 46) u47 47),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),(R (R Z5744 u103 103) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2660,(R Z6582 u95 95),Z2660,Z2660⟩⟩,⟨⟨Z251,Z4239,Z7294,Z251⟩,⟨Z1128,Z5200,Z1128,Z1128⟩,⟨Z2033,Z5839,Z2033,Z2033⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6775 u46 46),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨Z469,(R (R Z4577 u106 106) u124 124),Z7442,Z469⟩,⟨Z1288,(R Z5373 u106 106),Z1288,Z1288⟩,⟨Z2239,Z6126,Z2239,Z2239⟩,⟨(R u121 Z2937 121),Z6902,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4727 u124 124),Z7641,(R u15 Z711 15)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5578 u124 124),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),Z6354,(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3355,(R Z7018 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z3993 u78 78),Z7173,(R u4 Z149 4)⟩,⟨(R u68 Z1015 68),(R Z4894 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),(R Z5767 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2680,(R Z6658 u46 46),Z2680,Z2680⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4310,(R Z7334 u95 95),(R (R Z332 u79 79) u103 103)⟩,⟨Z1162,Z5257,Z1162,Z1162⟩,⟨(R Z2077 u103 103),Z5865,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u53 Z2819 53),(R Z6803 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4618,(R Z7465 u47 47),(R u4 Z548 4)⟩,⟨Z1331,(R Z5400 u124 124),Z1331,Z1331⟩,⟨Z2261,Z6182,Z2261,Z2261⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z6923 u95 95),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4788 u78 78) u103 103),(R Z7679 u47 47),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5669 u106 106) u124 124),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2495,Z6418,Z2495,Z2495⟩,⟨Z3422,(R Z7050 u47 47),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4040 u78 78) u124 124),Z7197,(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R Z5148 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1940,Z5789,Z1940,Z1940⟩,⟨(R Z2717 u124 124),(R Z6721 u30 30),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z4483,(R Z7379 u46 46),(R u68 Z367 68)⟩,⟨(R Z1204 u32 32),Z5281,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u121 Z2128 121),Z5998,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2881 u64 64) u184 184),(R Z6842 u30 30),(R (R Z2881 u64 64) u184 184),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨(R u68 Z587 68),Z4669,(R Z7491 u30 30),(R u68 Z587 68)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5528,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R Z6253 u30 30),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,⟨(R u121 Z3039 121),(R Z6943 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z885,(R Z4825 u78 78),(R (R (R Z7737 u30 30) u46 46) u95 95),Z885⟩,⟨Z1734,Z5697,Z1734,Z1734⟩,⟨Z2560,(R Z6478 u46 46),Z2560,Z2560⟩,⟨Z3519,Z7070,Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37780 ok37780)
