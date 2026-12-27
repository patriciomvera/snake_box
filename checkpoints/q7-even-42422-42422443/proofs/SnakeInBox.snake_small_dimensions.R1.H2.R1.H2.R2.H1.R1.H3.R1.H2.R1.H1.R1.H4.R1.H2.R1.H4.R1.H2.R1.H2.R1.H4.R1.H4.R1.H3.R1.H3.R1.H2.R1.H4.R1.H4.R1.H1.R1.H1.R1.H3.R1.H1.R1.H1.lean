import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s39750 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490135) (lf 1044919782924828692) (lf 155653)) (node (lf 3288670245) (lf 1026943867054456837) (lf 122058139205688) (lf 3288670245)) (node (lf 16040730767) (lf 125356406145124) (lf 16040730767) (lf 16040730767)) (node (lf 7315693613) (lf 15234203668) (lf 7315693613) (lf 7315693613))) (node (node (lf 1646737) (lf 3383707) (lf 999887088273063958) (lf 1646737)) (node (lf 11142328842871013457934) (lf 9297942734051098345516) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12618104419557713690646) (lf 981886979388571706) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2007219) (lf 124806381404208) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 12080218119) (lf 7969786158045244817434) (lf 10403111059)) (node (lf 11437512781245968695334) (lf 9371981911925203976236) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 16980386013) (lf 1135032458745249868) (lf 16980386013) (lf 16980386013)) (node (lf 1720444884832141422) (lf 1044912086343385100) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 157232310468622) (lf 1035930177802911802) (lf 999913477223612448) (lf 157232310468622)) (node (lf 1026930679425286276) (lf 8486529190285791756334) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394310) (lf 9298240000213807661152) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195173) (lf 6789122473134578204686) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204359) (lf 3375457) (lf 792724797103849492) (lf 1204359)) (node (lf 8560118009301034123428) (lf 1144037459110920199) (lf 114361960628284) (lf 8560118009301034123428)) (node (lf 62128917192781) (lf 1035930175722176566) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927727) (lf 1022435872735952918) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 94563100622855) (lf 855780696290361366) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 981879282806997036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061472918) (lf 8486484160886587736122) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549861) (lf 124808529051708) (lf 16980549861) (lf 16980549861))) (node (node (lf 963853893275631750) (lf 126455917625351) (lf 6493992592248802672672) (lf 963853893275631750)) (node (lf 11585104750433446281242) (lf 1135006073821823022) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332287299617) (lf 8412724221582542372950) (lf 53332287299617) (lf 53332287299617)) (node (lf 2072801) (lf 8560009903114404757516) (lf 2072801) (lf 2072801))) (node (node (lf 11476967587) (lf 119855693643852) (lf 104464610983972) (lf 11476967587)) (node (lf 5973286983) (lf 12080218166) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738601) (lf 9298240003512342544486) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260721) (lf 7674638246268285353998) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1613957) (lf 3359083) (lf 114354578489364) (lf 1613957)) (node (lf 12550758539) (lf 1080990361923141637) (lf 122058945577028) (lf 12550758539)) (node (lf 5839151171) (lf 1035945568885194806) (lf 5839151171) (lf 5839151171)) (node (lf 13577312605488510795824) (lf 1022413883174158368) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9961448974183116652550) (lf 94566926450732) (lf 882809990636142614) (lf 9961448974183116652550)) (node (lf 11879702701) (lf 981879282807177260) (lf 11879702701) (lf 11879702701)) (node (lf 1008925627905540248) (lf 8855473085556978401338) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783975) (lf 1022435875957178438) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877015) (lf 117656670355510) (lf 855780696961450016) (lf 14563877015)) (node (lf 12819325103) (lf 8486340039101441851438) (lf 12819325103) (lf 12819325103)) (node (lf 15101206689) (lf 1144031961552978006) (lf 15101206689) (lf 15101206689)) (node (lf 3178761) (lf 122058542514188) (lf 3178761) (lf 3178761))) (node (node (lf 99517413531813) (lf 981902375437156438) (lf 1044926379994873894) (lf 99517413531813)) (node (lf 15638077641) (lf 1135009372759359546) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 1022418279878557708) (lf 893027) (lf 893027)) (node (lf 3522875) (lf 990896381156360206) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335889) (lf 3375481) (lf 6493947550754970746902) (lf 335889)) (node (lf 95119232770189) (lf 1135039055815114759) (lf 8560226106682844512324) (lf 95119232770189)) (node (lf 14832787653) (lf 1035953265466703926) (lf 14832787653) (lf 14832787653)) (node (lf 16174948529) (lf 1022424878559035428) (lf 16174948529) (lf 16174948529))) (node (node (lf 9731956877) (lf 1035923578652311557) (lf 999920073622388758) (lf 9731956877)) (node (lf 12550840499) (lf 981879284820557868) (lf 12550840499) (lf 12550840499)) (node (lf 9224371956933029609626) (lf 1144031961552699468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072827) (lf 6051171644292049518604) (lf 2072827) (lf 2072827))) (node (node (lf 981886983751221386) (lf 139646903238710) (lf 1044923081459990560) (lf 981886983751221386)) (node (lf 4765294659) (lf 8486466139891008454702) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132901) (lf 9371981937213971415130) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277077) (lf 6124994650483552600078) (lf 3277077) (lf 3277077))) (node (node (lf 56628540203047) (lf 1026940570734198874) (lf 8560118009296671146032) (lf 56628540203047)) (node (lf 51132727140365) (lf 1144031965176905814) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056431) (lf 1022413881966198798) (lf 2056431) (lf 2056431)) (node (lf 3342663) (lf 693636807732150292) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548871) (lf 3277145) (lf 828750296124751892) (lf 548871)) (node (lf 7046832169) (lf 1035951068523839584) (lf 1044939579503476792) (lf 7046832169)) (node (lf 14966907023) (lf 126455917772902) (lf 14966907023) (lf 14966907023)) (node (lf 16175177957) (lf 124808529051668) (lf 16175177957) (lf 16175177957))) (node (node (lf 7379454317793767374980) (lf 3506559) (lf 8560027923010472411158) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 963869287847215148) (lf 97318524510351) (lf 97318524510351)) (node (lf 122610110881943) (lf 1080966172667117626) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 138003608895536) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 119858847760389) (lf 8560117997202043240474) (lf 14161240211)) (node (lf 1515577) (lf 1135001672419835948) (lf 1515577) (lf 1515577)) (node (lf 15101321435) (lf 131949449314380) (lf 15101321435) (lf 15101321435)) (node (lf 17114783983) (lf 855766401967898636) (lf 17114783983) (lf 17114783983))) (node (node (lf 6509830169) (lf 102263507845178) (lf 999920074293477408) (lf 6509830169)) (node (lf 12027664485213765386246) (lf 9371972905825460846638) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870067985174806694) (lf 9372081019704308629600) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326245) (lf 8117288046444081840142) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3514795) (lf 104465416192020) (lf 1335435)) (node (lf 3959791659) (lf 1035953267681312868) (lf 127556100358204) (lf 3959791659)) (node (lf 62128917192721) (lf 117653516156982) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 1022405086678351898) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 981879282806915079) (lf 8117360108436166410262) (lf 1155085)) (node (lf 1450033) (lf 1080958476085542956) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 9371927876426256826426) (lf 66526426882121) (lf 66526426882121)) (node (lf 16443547829) (lf 124807724646468) (lf 16443547829) (lf 16443547829))) (node (node (lf 1677910037) (lf 12080701560) (lf 7674584212968361459744) (lf 1677910037)) (node (lf 105015911276699) (lf 981880382318624814) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401054597152) (lf 9298167937122211463254) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195139) (lf 855775198061051916) (lf 3195139) (lf 3195139))) (node (node (lf 12013887651) (lf 125351037075463) (lf 122058542710820) (lf 12013887651)) (node (lf 7047028805) (lf 131953475846198) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404901) (lf 9372081023002843512934) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473719) (lf 8560081961807954444302) (lf 3473719) (lf 3473719)))) (node (node (node (lf 319495) (lf 3285391) (lf 127550328635412) (lf 319495)) (node (lf 33538393350187) (lf 126451891093511) (lf 972891881472720976) (lf 33538393350187)) (node (lf 12470404365078690807826) (lf 1144031961552699446) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 132507192074449) (lf 1022424878290599968) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 783705509597364358) (lf 1144008872278605868) (lf 122058542596118) (lf 783705509597364358)) (node (lf 16174686383) (lf 94566053675052) (lf 16174686383) (lf 16174686383)) (node (lf 50033349713947) (lf 1080966173204283450) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528305946681) (lf 124809469624400) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 972878685320454294) (lf 123154362794038) (lf 999895885037305888) (lf 972878685320454294)) (node (lf 139650796044462) (lf 9371783754641110941742) (lf 139650796044462) (lf 139650796044462)) (node (lf 811043) (lf 8855446081551400173658) (lf 811043) (lf 811043)) (node (lf 3293449) (lf 8560262104693537964044) (lf 3293449) (lf 3293449))) (node (node (lf 6641602578041397330052) (lf 1026938369496236037) (lf 1044939578295517222) (lf 6641602578041397330052)) (node (lf 6107537483) (lf 123157382692940) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 1022425976460066828) (lf 909387) (lf 909387)) (node (lf 3309885) (lf 999906878945787918) (lf 3309885) (lf 3309885)))) (node (node (node (lf 598057) (lf 3473785) (lf 7674539171474529533974) (lf 598057)) (node (lf 130303739076749) (lf 1144046255808168048) (lf 8117504250012521594950) (lf 130303739076749)) (node (lf 16443482309) (lf 1144039658134208566) (lf 16443482309) (lf 16443482309)) (node (lf 958547) (lf 1044959919126413348) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 1080959577141149742) (lf 6789122479731647971354) (lf 10805715085)) (node (lf 12550824083) (lf 8486511174787770613804) (lf 12550824083) (lf 12550824083)) (node (lf 53332555817037) (lf 119854821228620) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072701) (lf 855762003921321996) (lf 2072701) (lf 2072701))) (node (node (lf 14832377997) (lf 102259682131975) (lf 122058542678048) (lf 14832377997)) (node (lf 13624713411) (lf 8265123225404600696878) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 1135026961187274842) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162395) (lf 7305586271203111387150) (lf 3162395) (lf 3162395))) (node (node (lf 127004935774371) (lf 1080983764853276677) (lf 936853187909517360) (lf 127004935774371)) (node (lf 100344827885064449117683724) (lf 1080983769416859738) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859755) (lf 1022425976594284558) (lf 1859755) (lf 1859755)) (node (lf 3490125) (lf 792716001010696212) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 936836688792256532) (lf 286739)) (node (lf 12416524455) (lf 123153356161029) (lf 8560226100085774745656) (lf 12416524455)) (node (lf 999913480043151502) (lf 1135039059573309552) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15906676909) (lf 1022401787874983958) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812062219) (lf 126452897726469) (lf 855775198732140566) (lf 1812062219)) (node (lf 105015240155279) (lf 1035926881885274156) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976631495) (lf 8043744288718243676218) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 1022424879901212728) (lf 1859795) (lf 1859795))) (node (node (lf 151734215417860) (lf 123157382692869) (lf 936853186433122330) (lf 151734215417860)) (node (lf 1405189058262794264) (lf 837768498414829614) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 140202699612375) (lf 139646433427532) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114718399) (lf 6493947545257412608012) (lf 17114718399) (lf 17114718399))) (node (node (lf 15100813465) (lf 1135009369000722439) (lf 999890387747520548) (lf 15100813465)) (node (lf 14430036163) (lf 9371981913024715604014) (lf 14430036163) (lf 14430036163)) (node (lf 57731273498697) (lf 9371981942711529554020) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522861) (lf 855774098683625486) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3457381) (lf 990888681219162132) (lf 1597603)) (node (lf 11745468587) (lf 125353252028516) (lf 122059749982268) (lf 11745468587)) (node (lf 15101206729) (lf 126450682921014) (lf 15101206729) (lf 15101206729)) (node (lf 2089199) (lf 1022424877887946778) (lf 2089199) (lf 2089199))) (node (node (lf 9887797121270329483268) (lf 1026915281966759980) (lf 7674674279463350894614) (lf 9887797121270329483268)) (node (lf 62125695672361) (lf 837764093791649836) (lf 62125695672361) (lf 62125695672361)) (node (lf 12691900407449987498008) (lf 1008908579166224442) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8121147495) (lf 16846143678) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797333) (lf 138550545801340) (lf 6789149504627947126816) (lf 2214797333)) (node (lf 1126004372998078618) (lf 95665565122606) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321425) (lf 1026938370838528086) (lf 15101321425) (lf 15101321425)) (node (lf 3318163) (lf 7674638245168773726220) (lf 3318163) (lf 3318163))) (node (node (lf 10773096719422698307588) (lf 131948912148487) (lf 6789194543922755797030) (lf 10773096719422698307588)) (node (lf 13490512069) (lf 102266661601338) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388457) (lf 1144052852273938552) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227961) (lf 999900281875922958) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1368199) (lf 3457393) (lf 122058944577556) (lf 1368199)) (node (lf 26941055082509) (lf 1135033558995271782) (lf 990910678028746840) (lf 26941055082509)) (node (lf 1728659) (lf 119854821228598) (lf 1728659) (lf 1728659)) (node (lf 132507057856721) (lf 124809469231136) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288473615) (lf 95666437537838) (lf 999907978994302998) (lf 3288473615)) (node (lf 16174686377) (lf 8412679162496524402732) (lf 16174686377) (lf 16174686377)) (node (lf 104576584816600607743361050) (lf 1144016568390189114) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496543863466033208) (lf 138003609223256) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6107127819) (lf 131950321729590) (lf 7969822190140798730272) (lf 6107127819)) (node (lf 1564849) (lf 1026916379263598638) (lf 1564849) (lf 1564849)) (node (lf 1859747) (lf 8486529214475047567450) (lf 1859747) (lf 1859747)) (node (lf 3260685) (lf 792711602964168718) (lf 3260685) (lf 3260685))) (node (node (lf 8412526040113757855876) (lf 1035945571099918422) (lf 999913477626265638) (lf 8412526040113757855876)) (node (lf 1663115) (lf 12080578636) (lf 1663115) (lf 1663115)) (node (lf 614443) (lf 124809469067276) (lf 614443) (lf 614443)) (node (lf 3178821) (lf 8117504219226196017166) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1384583) (lf 3375485) (lf 6125039690877872898070) (lf 1384583)) (node (lf 1062946280693907596) (lf 139647037456504) (lf 999920077514702928) (lf 1062946280693907596)) (node (lf 134154915823812) (lf 1144040757645852726) (lf 134154915823812) (lf 134154915823812)) (node (lf 811091) (lf 124807321796646) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 1144009971790233646) (lf 8560009910810986151962) (lf 14027071633)) (node (lf 101167217918116) (lf 9371954890327439704108) (lf 101167217918116) (lf 101167217918116)) (node (lf 1567305453124927564) (lf 1035951066443415628) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 14020088513050675216444) (lf 8559928838321111941132) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 120957017735308) (lf 963872580610506759) (lf 999906880153747488) (lf 120957017735308)) (node (lf 1613893) (lf 9298140893534214635566) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 8855464099248444571744) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 8559964868217642598414) (lf 3522847) (lf 3522847))) (node (node (lf 1035920284480454790) (lf 119855693889626) (lf 999913478297354288) (lf 1035920284480454790)) (node (lf 14027415751) (lf 1026943872423198816) (lf 14027415751) (lf 14027415751)) (node (lf 9224444023323630321834) (lf 138003608616974) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3260753) (lf 936831191234035732) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3195229) (lf 828752495148040212) (lf 1138821)) (node (lf 15637749925) (lf 1135030260326170720) (lf 8560280143281303289912) (lf 15637749925)) (node (lf 1071978770662473870) (lf 1144052855897833596) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584211047) (lf 1022424877619511318) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476770955) (lf 98967589584903) (lf 7969741119849947774998) (lf 11476770955)) (node (lf 105015105872015) (lf 1144013272942362668) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076798002144061571270) (lf 963872582892437562) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 138003608961080) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 125356406251620) (lf 1044939577490210842) (lf 5838921751)) (node (lf 1531963) (lf 1008905284255219758) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 8855419057754612645974) (lf 1843297) (lf 1843297)) (node (lf 2089201) (lf 855771899526119436) (lf 2089201) (lf 2089201))) (node (node (lf 1335331) (lf 1144016568389681159) (lf 7969786163542802956324) (lf 1335331)) (node (lf 8486466154191170060422) (lf 1135002771931463726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 1135032458745413732) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 999890386271125518) (lf 3457327) (lf 3457327)))) (node (node (node (lf 303109) (lf 3424615) (lf 972878680487821332) (lf 303109)) (node (lf 11745452195) (lf 1135032459349426276) (lf 1044953867785797692) (lf 11745452195)) (node (lf 16174948497) (lf 139646433067062) (lf 16174948497) (lf 16174948497)) (node (lf 62129856913457) (lf 1044959918455324698) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 774698310208405636) (lf 1035922481221517356) (lf 104463671459862) (lf 774698310208405636)) (node (lf 91882494582086001678942224) (lf 8855274919476792344620) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564384969) (lf 8855464078357723643962) (lf 14564384969) (lf 14564384969)) (node (lf 8523800663) (lf 1022435875822960708) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972959257) (lf 139650057429118) (lf 7969741125347505913888) (lf 5972959257)) (node (lf 68723570860077) (lf 7896044228741662457902) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101304993) (lf 1080981566367072342) (lf 15101304993) (lf 15101304993)) (node (lf 3482023) (lf 104463000371212) (lf 3482023) (lf 3482023))) (node (node (lf 95119098552483) (lf 138547391594572) (lf 999900283486535718) (lf 95119098552483)) (node (lf 14027399365) (lf 1026922981702271034) (lf 14027399365) (lf 14027399365)) (node (lf 1049465172316979368) (lf 1022405085738827788) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391803) (lf 882809990099271694) (lf 3391803) (lf 3391803)))) (node (node (node (lf 204807) (lf 3391859) (lf 1044953867785797652) (lf 204807)) (node (lf 90673421184014633310388236) (lf 131950321795184) (lf 1044956072580546652) (lf 90673421184014633310388236)) (node (lf 14698569923) (lf 1080987063388209206) (lf 14698569923) (lf 14698569923)) (node (lf 132507057660081) (lf 1022413883442593828) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957261) (lf 963865986829303854) (lf 999913476552523798) (lf 5435957261)) (node (lf 3959873587) (lf 9298122878036193493036) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 1026938369496236108) (lf 122610245066907) (lf 122610245066907)) (node (lf 1024123) (lf 138004280361064) (lf 1024123) (lf 1024123))) (node (node (lf 14698111123) (lf 138546787041285) (lf 936836688792485920) (lf 14698111123)) (node (lf 1515681) (lf 1135002771931103278) (lf 1515681) (lf 1515681)) (node (lf 107598678076773038304280612) (lf 9371972930014716657754) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244303) (lf 122055320305678) (lf 3244303) (lf 3244303))) (node (node (lf 56628540153895) (lf 117656804851798) (lf 828759092486406192) (lf 56628540153895)) (node (lf 51132458688581) (lf 1008923976355545174) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056429) (lf 1022401787338113038) (lf 2056429) (lf 2056429)) (node (lf 3342661) (lf 8560262105793049591822) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384581) (lf 3473789) (lf 7231844335302459260950) (lf 1384581)) (node (lf 26941189316623) (lf 783720896786710572) (lf 1044957174105440348) (lf 26941189316623)) (node (lf 48934106587207) (lf 138546787582006) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023669) (lf 1022435873809694758) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 102266662068282) (lf 8560036932408750424090) (lf 1543675923)) (node (lf 134152566751396) (lf 9298185928430976794668) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101305051) (lf 1144037459110920268) (lf 15101305051) (lf 15101305051)) (node (lf 16980484317) (lf 792710503452540940) (lf 16980484317) (lf 16980484317))) (node (node (lf 2214813711) (lf 1008908580038639674) (lf 8117459193125526880288) (lf 2214813711)) (node (lf 11953940561512800755716) (lf 8855446057362144362542) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563297027211302) (lf 8855473106447699329120) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277089) (lf 7231817309306648477710) (lf 3277089) (lf 3277089))) (node (node (lf 2751782949) (lf 1135026961187028999) (lf 999920075367219248) (lf 2751782949)) (node (lf 16040730823) (lf 1135030263480287328) (lf 16040730823) (lf 16040730823)) (node (lf 7584194637) (lf 124805575901204) (lf 7584194637) (lf 7584194637)) (node (lf 3277139) (lf 720660604922314772) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 90119) (lf 3539287) (lf 738678302235164692) (lf 90119)) (node (lf 3825541157) (lf 1026943869269082208) (lf 936853188446388280) (lf 3825541157)) (node (lf 14966939847) (lf 1135032462503542884) (lf 14966939847) (lf 14966939847)) (node (lf 8389501005) (lf 15235268628) (lf 8389501005) (lf 8389501005))) (node (node (lf 1384601) (lf 3408255) (lf 8560009908611962896406) (lf 1384601)) (node (lf 11142328842871013425166) (lf 98967589666860) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12618104419007622332438) (lf 1008908577555447866) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056439) (lf 1022424879364341808) (lf 2056439) (lf 2056439))) (node (node (lf 12013723795) (lf 12080701516) (lf 999895884634652698) (lf 12013723795)) (node (lf 11437512781245968695318) (lf 1080958476622889004) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1843421) (lf 1144039658134208588) (lf 1843421) (lf 1843421)) (node (lf 210015244730486) (lf 5903633720499123699724) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 157232310435854) (lf 1035930177937129530) (lf 8560226086891635212320) (lf 157232310435854)) (node (lf 1630279) (lf 8855464071760653877294) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 9372026976508780085344) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227941) (lf 855771899660337166) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335431) (lf 3408225) (lf 122056931065876) (lf 1335431)) (node (lf 1400875) (lf 1144037459715145824) (lf 118760007204924) (lf 1400875)) (node (lf 53331750395921) (lf 1080966172666970166) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523735087) (lf 124809469149206) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476885643) (lf 94567060308012) (lf 7231916392896497319958) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 1008900880973873196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798001593970114710) (lf 8855419042361449857082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072821) (lf 15235530812) (lf 2072821) (lf 2072821))) (node (node (lf 117657945956486) (lf 126455917895782) (lf 6789140497428692369440) (lf 117657945956486)) (node (lf 11585104750433446215706) (lf 1144013273076580398) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1585320401323098192) (lf 8486511197877514797142) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1974497) (lf 855774098549407756) (lf 1974497) (lf 1974497))) (node (node (lf 12013838499) (lf 119855827861580) (lf 936838887815741476) (lf 12013838499)) (node (lf 7047028807) (lf 119858847760438) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642313) (lf 9372026979807314968678) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309873) (lf 7969786151448175050766) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3391851) (lf 118753161871380) (lf 1105927)) (node (lf 6862972516324592599178) (lf 1080990363332509798) (lf 936857586895552582) (lf 6862972516324592599178)) (node (lf 5839151123) (lf 1080981565829988406) (lf 5839151123) (lf 5839151123)) (node (lf 13577312605488242360368) (lf 1022418281220735008) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 96216999387275) (lf 1135001672419213317) (lf 936853186164686870) (lf 96216999387275)) (node (lf 132503030849709) (lf 1008900880974053420) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794139) (lf 1035930176930496570) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 138003609075782) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416458905) (lf 119855693643830) (lf 7231916398394055458848) (lf 12416458905)) (node (lf 17114325179) (lf 8855274920576303972398) (lf 17114325179) (lf 17114325179)) (node (lf 8302034753247350751392) (lf 9372081014206750490710) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211529) (lf 1044939576550686732) (lf 3211529) (lf 3211529))) (node (node (lf 125905692598437) (lf 981902375571374166) (lf 936853187238428710) (lf 125905692598437)) (node (lf 15638143177) (lf 1144016572014116922) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 124803965485068) (lf 893003) (lf 893003)) (node (lf 3195197) (lf 122058542530574) (lf 3195197) (lf 3195197)))) (node (node (node (lf 598033) (lf 3408249) (lf 6789095455934860443670) (lf 598033)) (node (lf 97318390243469) (lf 1135039056553410672) (lf 8560262135479863541828) (lf 97318390243469)) (node (lf 14832836805) (lf 1080989262411497526) (lf 14832836805) (lf 14832836805)) (node (lf 8892402629997261095088) (lf 1022425978070679588) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805715087) (lf 1035923580733145134) (lf 8560280124589605617686) (lf 10805715087)) (node (lf 12148170915) (lf 9298140892434703007788) (lf 12148170915) (lf 12148170915)) (node (lf 9224362949183415074970) (lf 1008926169741606988) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089211) (lf 6493893502061884063756) (lf 2089211) (lf 2089211))) (node (node (lf 10805797005) (lf 139647037456438) (lf 936853186835775520) (lf 10805797005)) (node (lf 5570601027) (lf 8855401021365870575662) (lf 5570601027) (lf 5570601027)) (node (lf 134705812644005) (lf 1080983765390327898) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293461) (lf 6493929531958414721038) (lf 3293461) (lf 3293461))) (node (node (lf 88859811084653856798556166) (lf 1026940570868416602) (lf 104465416290352) (lf 88859811084653856798556166)) (node (lf 59929625468941) (lf 1008926175378800730) (lf 59929625468941) (lf 59929625468941)) (node (lf 1958091) (lf 1022418280012775438) (lf 1958091) (lf 1958091)) (node (lf 3375437) (lf 720658405899026452) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155659) (lf 3293529) (lf 87964957016084) (lf 155659)) (node (lf 7046897705) (lf 1035951068658057312) (lf 7674737348549831868472) (lf 7046897705)) (node (lf 16040648847) (lf 1135033562015170662) (lf 16040648847) (lf 16040648847)) (node (lf 16980517101) (lf 124809065988116) (lf 16980517101) (lf 16980517101))) (node (node (lf 1138699) (lf 3539327) (lf 6494001593950499291158) (lf 1138699)) (node (lf 105015240155303) (lf 981883686356729900) (lf 105015240155303) (lf 105015240155303)) (node (lf 135804250415303) (lf 102262635069498) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056419) (lf 1044959919931719728) (lf 2056419) (lf 2056419))) (node (node (lf 945853788618670227) (lf 119858848112730) (lf 104463939895322) (lf 945853788618670227)) (node (lf 66524279136297) (lf 1144008871808794668) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101321431) (lf 1135039055815114828) (lf 15101321431) (lf 15101321431)) (node (lf 17114783967) (lf 7674521151578461880332) (lf 17114783967) (lf 17114783967))) (node (node (lf 6509830161) (lf 102263642062906) (lf 8560280130087163756576) (lf 6509830161)) (node (lf 12027736542807803314182) (lf 8855473078959908634670) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 8855473108646722584676) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 999887087736193038) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3375461) (lf 882802288551657492) (lf 1597579)) (node (lf 3959808043) (lf 1080989263820882020) (lf 1044942872669356092) (lf 3959808043)) (node (lf 12396644407632368042000) (lf 119852807847990) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718439) (lf 1022418280818081818) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217707533) (lf 1008900883457245228) (lf 999895884366217238) (lf 42334217707533)) (node (lf 62125695688749) (lf 94566053494828) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526426882073) (lf 8412724206189379584058) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007221) (lf 138002669486160) (lf 2007221) (lf 2007221))) (node (node (lf 2214797335) (lf 138550545711109) (lf 999889287967440928) (lf 2214797335)) (node (lf 105015911211163) (lf 1008901980485500974) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025212113) (lf 9371954913417183887446) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227907) (lf 999890386136907788) (lf 3227907) (lf 3227907))) (node (node (lf 8338730055520019054755) (lf 126450682920965) (lf 1044939578161299492) (lf 8338730055520019054755)) (node (lf 5973352521) (lf 12080578614) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404873) (lf 1135039055815180400) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506487) (lf 855785093800067086) (lf 3506487) (lf 3506487)))) (node (node (node (lf 581639) (lf 3375473) (lf 114361960628244) (lf 581639)) (node (lf 33538124898341) (lf 126452897874022) (lf 990906279982235728) (lf 33538124898341)) (node (lf 1761491) (lf 1008926169741606966) (lf 1761491) (lf 1761491)) (node (lf 16175194321) (lf 1022425977802244128) (lf 16175194321) (lf 16175194321))) (node (node (lf 1187857) (lf 1144008872412823596) (lf 1044939577221775382) (lf 1187857)) (node (lf 11879686313) (lf 1135001672419475500) (lf 11879686313) (lf 11879686313)) (node (lf 12765696388745191374922) (lf 9298239979323086733370) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 66527500640313) (lf 138003609157712) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1269787) (lf 125353251864630) (lf 8560081971703559094304) (lf 1269787)) (node (lf 12819308721) (lf 963865983540887598) (lf 12819308721) (lf 12819308721)) (node (lf 1876195) (lf 1008926171352268890) (lf 1876195) (lf 1876195)) (node (lf 3326217) (lf 675618010907705358) (lf 3326217) (lf 3326217))) (node (node (lf 8412490009117514285188) (lf 1026938371710943318) (lf 999907980068044838) (lf 8412490009117514285188)) (node (lf 5167996939) (lf 125356405981260) (lf 5167996939) (lf 5167996939)) (node (lf 909355) (lf 1022431474018287628) (lf 909355) (lf 909355)) (node (lf 3326269) (lf 8560172033800502018062) (lf 3326269) (lf 3326269)))) (node (node (node (lf 79791760605869320014184452) (lf 3506553) (lf 999883789738131478) (lf 79791760605869320014184452)) (node (lf 792728653582860428) (lf 138547391594616) (lf 999913479773749318) (lf 792728653582860428)) (node (lf 1098999269854691524) (lf 1080990361923141686) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 958515) (lf 1022413883576811558) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 95666438078510) (lf 855771900465643546) (lf 11879456909)) (node (lf 837768498751226002) (lf 8855446056262632734764) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 68725987057755) (lf 1135026961187029068) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 7674485122781442850828) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10738679948) (lf 102263641702458) (lf 1044939577892864032) (lf 10738679948)) (node (lf 13624729795) (lf 8486484154289517969454) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 1144034160576233562) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408159) (lf 7674521152677973508110) (lf 3408159) (lf 3408159))) (node (node (lf 127005338427555) (lf 1080983766262743130) (lf 990896383438061616) (lf 127005338427555)) (node (lf 100344827939109294114947084) (lf 119858848006234) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056395) (lf 1022431474152505358) (lf 2056395) (lf 2056395)) (node (lf 3539277) (lf 828744798566531092) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 548883) (lf 3473755) (lf 972865486348091412) (lf 548883)) (node (lf 15637749927) (lf 123154228772960) (lf 999917876880801848) (lf 15637749927)) (node (lf 1071971074081079438) (lf 1144046258828066928) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16980484269) (lf 1022405086409916438) (lf 16980484269) (lf 16980484269))) (node (node (lf 5033385995) (lf 139647037456389) (lf 7231871356900223533078) (lf 5033385995)) (node (lf 131403519221903) (lf 1080962878159061036) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804653068487) (lf 8265105217603160948794) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 1022425979412856888) (lf 1859763) (lf 1859763))) (node (node (lf 3691192343) (lf 123157382996064) (lf 972881983452151834) (lf 3691192343)) (node (lf 12416622761) (lf 98967724064814) (lf 12416622761) (lf 12416622761)) (node (lf 17114587355) (lf 1144052852273938508) (lf 17114587355) (lf 17114587355)) (node (lf 17114587327) (lf 855768600991186956) (lf 17114587327) (lf 17114587327))) (node (node (lf 1319057) (lf 1135009369739460666) (lf 8560036937906308562980) (lf 1319057)) (node (lf 15503777987) (lf 1080959576134516782) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642343) (lf 1080989262948466788) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 999889286759481358) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 122057602236436) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 125352379449351) (lf 1044949469739221052) (lf 11611234467)) (node (lf 16174948553) (lf 131948912148534) (lf 16174948553) (lf 16174948553)) (node (lf 17114718383) (lf 1022431474957811738) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731940491) (lf 1026915279751708679) (lf 7969822184643240591382) (lf 9731940491)) (node (lf 62125695672337) (lf 8264979109117012951084) (lf 62125695672337) (lf 62125695672337)) (node (lf 12691900403601495359512) (lf 9298167921729048674362) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147479) (lf 127558584090728) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410069) (lf 139650057355269) (lf 855775199403229216) (lf 3825410069)) (node (lf 1126004372998013082) (lf 1135002771930923054) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101321377) (lf 8855473100950141190230) (lf 15101321377) (lf 15101321377)) (node (lf 3326211) (lf 999895883695128588) (lf 3326211) (lf 3326211))) (node (node (lf 88255274378863047984037892) (lf 131950455947340) (lf 792724797909237798) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 963872586918969402) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110461640) (lf 1022395190134030348) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277113) (lf 8560117990604973473806) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1630343) (lf 3482023) (lf 1044943972181000212) (lf 1630343)) (node (lf 33538393350157) (lf 1144040757645852677) (lf 122060287754328) (lf 33538393350157)) (node (lf 14698602707) (lf 1135026961187029046) (lf 14698602707) (lf 14698602707)) (node (lf 132507057856689) (lf 138003608764448) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5435957263) (lf 837765197128482862) (lf 8560181045397803286550) (lf 5435957263)) (node (lf 16174686353) (lf 8486466138791496826924) (lf 16174686353) (lf 16174686353)) (node (lf 12765696388194831515674) (lf 9372080998813587701818) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 113643491687329514818043960) (lf 1044959922616074328) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6107389979) (lf 131948911968263) (lf 999900283083882528) (lf 6107389979)) (node (lf 1564833) (lf 1035923578652557358) (lf 1564833) (lf 1564833)) (node (lf 1876069) (lf 8855464095949909688410) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 78069352267790) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 1080981567239487574) (lf 8560226090190170095654) (lf 1368103)) (node (lf 14698504387) (lf 138550545711180) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133264657432618) (lf 138003608600588) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227973) (lf 999913476015652878) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646727) (lf 3391869) (lf 6493974572352735019030) (lf 1646727)) (node (lf 1062944631225090188) (lf 1144052852743716988) (lf 8560280156475442823248) (lf 1062944631225090188)) (node (lf 134155184259268) (lf 131949449314358) (lf 134155184259268) (lf 134155184259268)) (node (lf 811059) (lf 1022424878693253158) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 1144009971924451374) (lf 6494001596149522546714) (lf 14027202705)) (node (lf 1098979476296319140) (lf 8486529189186280128556) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1567320846287716428) (lf 1080987063388209228) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 14020088513050138345532) (lf 675616911396077580) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14765211788) (lf 981886979388424197) (lf 8560172043696106668064) (lf 14765211788)) (node (lf 55530505150531) (lf 9371927869829187059758) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273252903) (lf 1026943868396666976) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178785) (lf 6493947546356924235790) (lf 3178785) (lf 3178785))) (node (node (lf 1035923583082487942) (lf 119855828107354) (lf 8560226095687728234544) (lf 1035923583082487942)) (node (lf 14966989003) (lf 1035951071677956192) (lf 14966989003) (lf 14966989003)) (node (lf 1941613) (lf 1044959917650018318) (lf 1941613) (lf 1941613)) (node (lf 3342673) (lf 972859988789870612) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 882795691481792532) (lf 1204357)) (node (lf 12416589993) (lf 1135030260460388448) (lf 1044957171689521208) (lf 12416589993)) (node (lf 1712209) (lf 102259682132022) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 1022425977131155478) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624254603) (lf 94566925910060) (lf 999890386807996438) (lf 13624254603)) (node (lf 131404458746023) (lf 837764092583657516) (lf 131404458746023) (lf 131404458746023)) (node (lf 8191327264458147414166) (lf 9298122885732774887482) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389599349) (lf 1044959920468590648) (lf 8389599349) (lf 8389599349))) (node (node (lf 84023517546404981246148614) (lf 125356405981191) (lf 7969930273233320935450) (lf 84023517546404981246148614)) (node (lf 33539064487963) (lf 1026919682764734510) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555800657) (lf 981902374564741206) (lf 53332555800657) (lf 53332555800657)) (node (lf 2089185) (lf 7231844329804901122060) (lf 2089185) (lf 2089185))) (node (node (lf 2617548835) (lf 1144016568994218042) (lf 999895885305741348) (lf 2617548835)) (node (lf 1646665) (lf 1144009971320422446) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 1144039658134372452) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522863) (lf 8560036925811680657422) (lf 3522863) (lf 3522863)))) (node (node (node (lf 565253) (lf 3457383) (lf 122058139172884) (lf 565253)) (node (lf 12550791339) (lf 1135032459483644004) (lf 122060555386940) (lf 12550791339)) (node (lf 1080987069898621072) (lf 981902372551442486) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129454063665) (lf 1022407286104293408) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 1035922481355735084) (lf 936831191234347030) (lf 1171471)) (node (lf 11216124826914795126800) (lf 9297996777246626889772) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564384921) (lf 1026922977675739194) (lf 14564384921) (lf 14564384921)) (node (lf 8523800631) (lf 124809469526084) (lf 8523800631) (lf 8523800631))) (node (node (lf 5973155865) (lf 102263507337270) (lf 999890387479085088) (lf 5973155865)) (node (lf 173726931304492) (lf 8043618181331607306286) (lf 173726931304492) (lf 173726931304492)) (node (lf 15101272273) (lf 9298239994716249522262) (lf 15101272273) (lf 15101272273)) (node (lf 3514795) (lf 936825693676208140) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499043) (lf 138547525812300) (lf 8560118003799113007142) (lf 99517413499043)) (node (lf 14564270277) (lf 1035930180957028410) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110232232) (lf 1022407284762116108) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3440955) (lf 891817189354029070) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335879) (lf 3424627) (lf 1044956066809085972) (lf 335879)) (node (lf 90673421238057828838834188) (lf 131950456012912) (lf 127558248546408) (lf 90673421238057828838834188)) (node (lf 14698569875) (lf 123153356161078) (lf 14698569875) (lf 14698569875)) (node (lf 16175145169) (lf 1022418281489170468) (lf 16175145169) (lf 16175145169))) (node (node (lf 3288604689) (lf 981880385338818606) (lf 8560226081394077073430) (lf 3288604689)) (node (lf 3691405331) (lf 8265123224305089069100) (lf 3691405331) (lf 3691405331)) (node (lf 122610245001371) (lf 1080981565829988428) (lf 122610245001371) (lf 122610245001371)) (node (lf 1040507) (lf 639588114242846732) (lf 1040507) (lf 1040507))) (node (node (lf 12550627467) (lf 138547391594550) (lf 972865486348320800) (lf 12550627467)) (node (lf 1450145) (lf 1144009971320061998) (lf 1450145) (lf 1450145)) (node (lf 107598382910851810972958756) (lf 8855473103149164445786) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178773) (lf 1044913185855012878) (lf 3178773) (lf 3178773))) (node (node (lf 30239724199971) (lf 1135024762902249558) (lf 7674674293757002055728) (lf 30239724199971)) (node (lf 51132458688525) (lf 1080981570393604182) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941707) (lf 1022405085873045518) (lf 1941707) (lf 1941707)) (node (lf 3162439) (lf 999920073085517838) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646725) (lf 3506557) (lf 7674566193072293806102) (lf 1646725)) (node (lf 25841409253391) (lf 6862972516317008347180) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106488855) (lf 139646433427510) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056437) (lf 138003608813606) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 102266661453831) (lf 6789194537325686030362) (lf 1812111379)) (node (lf 134152768102564) (lf 9371972904725949218860) (lf 134152768102564) (lf 134152768102564)) (node (lf 16980353243) (lf 1035953265466703948) (lf 16980353243) (lf 16980353243)) (node (lf 1139548161054703836) (lf 882782497342128140) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2214780943) (lf 1008908577555300359) (lf 999907979665391648) (lf 2214780943)) (node (lf 13490495683) (lf 1008901982096457774) (lf 13490495683) (lf 13490495683)) (node (lf 135805324288199) (lf 1035951067651424352) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391779) (lf 999883789201260558) (lf 3391779) (lf 3391779))) (node (node (lf 3288670247) (lf 1135026961925505114) (lf 1044957171152650288) (lf 3288670247)) (node (lf 14027382927) (lf 1144037462735044704) (lf 14027382927) (lf 14027382927)) (node (lf 7584194605) (lf 124805710135316) (lf 7584194605) (lf 7584194605)) (node (lf 3342675) (lf 792718200033984532) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 155655) (lf 3211609) (lf 747685501624123412) (lf 155655)) (node (lf 7046766629) (lf 1026943869403299936) (lf 990896383974932536) (lf 7046766629)) (node (lf 13624729743) (lf 1144039661758300260) (lf 13624729743) (lf 13624729743)) (node (lf 8389500973) (lf 124807723646996) (lf 8389500973) (lf 8389500973))) (node (node (lf 1646745) (lf 3441023) (lf 855774099220496406) (lf 1646745)) (node (lf 11142328842320922066958) (lf 837768498280611884) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 122610110881991) (lf 1026922976333365306) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 1022431476434206768) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 117659824857174) (lf 7674674281662374150170) (lf 14161207443)) (node (lf 11437512781245968597014) (lf 9298239971626505338924) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16980386013) (lf 1080990361923141708) (lf 16980386013) (lf 16980386013)) (node (lf 210015244730478) (lf 6124994649384040972300) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 157231907782670) (lf 1080966174076698682) (lf 999917875270189088) (lf 157231907782670)) (node (lf 56630687899719) (lf 1026916380605972526) (lf 56630687899719) (lf 56630687899719)) (node (lf 8781695141208057757862) (lf 1135030259722158176) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260709) (lf 7305631307199385174030) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597575) (lf 3473761) (lf 1044926379994693652) (lf 1597575)) (node (lf 3154485291) (lf 1035953265466703877) (lf 120959030493244) (lf 3154485291)) (node (lf 62127843418129) (lf 1135009369000722486) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194343) (lf 138003608682518) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 963864887183458348) (lf 7674638250666331865110) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 1026915279751790636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1777753) (lf 981886981401952314) (lf 1777753) (lf 1777753)) (node (lf 16980549813) (lf 16846143548) (lf 16980549813) (lf 16980549813))) (node (node (lf 117657878806662) (lf 131953476018288) (lf 855774099891585056) (lf 117657878806662)) (node (lf 94905178115550791936065562) (lf 95662612332590) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401323098144) (lf 8855446079352376918102) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 139654890127584) (lf 7674584201973245181964) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 11476983971) (lf 123154362794060) (lf 122056797028388) (lf 11476983971)) (node (lf 5436416069) (lf 123157382692918) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642281) (lf 1135033558257041510) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408183) (lf 8117360104038119899150) (lf 3408183) (lf 3408183)))) (node (node (node (lf 122887) (lf 3457387) (lf 120952453562388) (lf 122887)) (node (lf 1417261) (lf 1080990363466727526) (lf 972886383914582086) (lf 1417261)) (node (lf 6107586627) (lf 117655797940278) (lf 6107586627) (lf 6107586627)) (node (lf 13577312604388730732592) (lf 124805307662368) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11745239183) (lf 1135001673023848492) (lf 972881983183716374) (lf 11745239183)) (node (lf 11879702697) (lf 1026915279751970860) (lf 11879702697) (lf 11879702697)) (node (lf 51133398278219) (lf 9298194943326812946490) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781975) (lf 1044959921408114758) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942553) (lf 119855827861558) (lf 7674638256163890004000) (lf 14563942553)) (node (lf 17114325167) (lf 837765196256067630) (lf 17114325167) (lf 17114325167)) (node (lf 827491) (lf 8412724223781565628506) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 7674728317161321299980) (lf 3227913) (lf 3227913))) (node (node (lf 125906229469349) (lf 1008923973201428566) (lf 990896382766972966) (lf 125906229469349)) (node (lf 1663051) (lf 117659824472140) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 124807321583628) (lf 892971) (lf 892971)) (node (lf 3244349) (lf 1044939576684904462) (lf 3244349) (lf 3244349)))) (node (node (node (lf 335897) (lf 3424633) (lf 855768601662275606) (lf 335897)) (node (lf 130304007577765) (lf 1144046255204073477) (lf 1044957172494827588) (lf 130304007577765)) (node (lf 16443482329) (lf 125352379449398) (lf 16443482329) (lf 16443482329)) (node (lf 974965) (lf 1022431475628900388) (lf 974965) (lf 974965))) (node (node (lf 11879456911) (lf 1035923580867362862) (lf 1044957169407819798) (lf 11879456911)) (node (lf 12148170899) (lf 9371927868729675431980) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956382669815962) (lf 1026940568519524428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056411) (lf 6789041407241773760524) (lf 2056411) (lf 2056411))) (node (node (lf 14832378011) (lf 102259682131973) (lf 972881983854805024) (lf 14832378011)) (node (lf 5570650179) (lf 963865985822670894) (lf 5570650179) (lf 5570650179)) (node (lf 128108474179749) (lf 9298239996915272777818) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326229) (lf 6789077437138304417806) (lf 3326229) (lf 3326229))) (node (node (lf 88859811120682653817520134) (lf 1035947767908483077) (lf 990888681219260464) (lf 88859811120682653817520134)) (node (lf 100344827939109294114947140) (lf 1026940573888315482) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958059) (lf 124804099702798) (lf 1958059) (lf 1958059)) (node (lf 3440973) (lf 738672804676943892) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 104464342319124) (lf 286731)) (node (lf 11342766245) (lf 1080987064797626464) (lf 999907981276004408) (lf 11342766245)) (node (lf 16040845455) (lf 1144040761269928038) (lf 16040845455) (lf 16040845455)) (node (lf 16175177901) (lf 16846143508) (lf 16175177901) (lf 16175177901))) (node (node (lf 1006739467) (lf 117656804573189) (lf 6789149499130388987926) (lf 1006739467)) (node (lf 97318524477583) (lf 1008905284121002028) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441649815) (lf 1135009369000869946) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 124806918275128) (lf 2056403) (lf 2056403))) (node (node (lf 1243006692703223812) (lf 119858847760391) (lf 122056125939738) (lf 1243006692703223812)) (node (lf 66524279136281) (lf 9372080991117006307372) (lf 66524279136281) (lf 66524279136281)) (node (lf 17114603743) (lf 1144046255204073548) (lf 17114603743) (lf 17114603743)) (node (lf 17114783935) (lf 999881590043754508) (lf 17114783935) (lf 17114783935))) (node (node (lf 1297089471455625232) (lf 1135009369000722437) (lf 1044957170078908448) (lf 1297089471455625232)) (node (lf 14430052551) (lf 1035923579860729902) (lf 14430052551) (lf 14430052551)) (node (lf 62129454243941) (lf 1035953266674679908) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309863) (lf 8560009904213916385294) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3391845) (lf 936845484885409812) (lf 1335443)) (node (lf 3959775267) (lf 1080989262411497479) (lf 972891874627551292) (lf 3959775267)) (node (lf 12396716465226405969936) (lf 123151745384502) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1958119) (lf 124804905009178) (lf 1958119) (lf 1958119))) (node (node (lf 9887652990688889487364) (lf 1008900883591462956) (lf 8560081966206000955414) (lf 9887652990688889487364)) (node (lf 62125695688745) (lf 1135001672419295276) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526963769417) (lf 8486511182484352008250) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023543) (lf 14899724387) (lf 2023543) (lf 2023543))) (node (node (lf 3825410071) (lf 138550545784956) (lf 8560027928508030550048) (lf 3825410071)) (node (lf 102816351084699) (lf 1026916379263418414) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321437) (lf 8486529212276024311894) (lf 15101321437) (lf 15101321437)) (node (lf 3260675) (lf 8560036924712169029644) (lf 3260675) (lf 3260675))) (node (node (lf 1351717) (lf 126452897726540) (lf 999913477492047908) (lf 1351717)) (node (lf 7047094345) (lf 138550545711158) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404841) (lf 1144046255204139120) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522871) (lf 7231952417295469838350) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1171591) (lf 3408241) (lf 14899724308) (lf 1171591)) (node (lf 33538124898317) (lf 1135033558256893957) (lf 122059750883408) (lf 33538124898317)) (node (lf 1794259) (lf 1026940568519524406) (lf 1794259) (lf 1794259)) (node (lf 16175194289) (lf 1022431475360464928) (lf 16175194289) (lf 16175194289))) (node (node (lf 1140973581) (lf 98967724531758) (lf 999906879482658838) (lf 1140973581)) (node (lf 11879686289) (lf 1144008871808434220) (lf 11879686289) (lf 11879686289)) (node (lf 12765696388745191374874) (lf 9372026955618059157562) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 13872496543863466164312) (lf 1044959922079203408) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3959644179) (lf 126452897726518) (lf 855785095008026656) (lf 3959644179)) (node (lf 12819308705) (lf 981880382318805038) (lf 12819308705) (lf 12819308705)) (node (lf 1892579) (lf 9298167939321234718810) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 693632409685622798) (lf 3195149) (lf 3195149))) (node (node (lf 8412526037914533249156) (lf 1026938371845161046) (lf 8560181054193896308774) (lf 8412526037914533249156)) (node (lf 1663171) (lf 126455917625420) (lf 1663171) (lf 1663171)) (node (lf 811083) (lf 1022435872064864268) (lf 811083) (lf 811083)) (node (lf 3350935) (lf 8117459183229922230286) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187975) (lf 3187075) (lf 8559982887014198624278) (lf 1187975)) (node (lf 1062946280693907620) (lf 138547525812344) (lf 999917878491414608) (lf 1062946280693907620)) (node (lf 120960776290500) (lf 126451891093558) (lf 120960776290500) (lf 120960776290500)) (node (lf 974931) (lf 1022418281623388198) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 1135002772535476270) (lf 8117288053041151606810) (lf 14026940557)) (node (lf 101716973740197) (lf 1008900882584829996) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725718605901) (lf 1144034160575987788) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050675347548) (lf 8117206980551277395980) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 120957017735308) (lf 963872580610506757) (lf 7305793446681575456800) (lf 120957017735308)) (node (lf 14161600707) (lf 8855419035764380090414) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 9372081016405773746266) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440927) (lf 8117243010447808053262) (lf 3440927) (lf 3440927))) (node (node (lf 783718705347707014) (lf 1080983764853276679) (lf 122058542809136) (lf 783718705347707014)) (node (lf 100344827939107644646129676) (lf 1135026964945403994) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056363) (lf 1022435872199081998) (lf 2056363) (lf 2056363)) (node (lf 3211601) (lf 82467398795284) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 122056528363540) (lf 548899)) (node (lf 11879653541) (lf 123153356161031) (lf 8560262128882793775160) (lf 11879653541)) (node (lf 1071978771065159822) (lf 138550545711224) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1135039063399366828) (lf 1022418280549646358) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9597722763) (lf 783720902088310828) (lf 7305658333195195957270) (lf 9597722763)) (node (lf 96218744414351) (lf 98967590207532) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609976533143) (lf 8486466146488078221370) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 1022431476971077688) (lf 1728691) (lf 1728691))) (node (node (lf 5838675991) (lf 123157383012448) (lf 990896381961666586) (lf 5838675991)) (node (lf 12416622745) (lf 963869287981432878) (lf 12416622745) (lf 12416622745)) (node (lf 17114587351) (lf 8265123247394833252438) (lf 17114587351) (lf 17114587351)) (node (lf 9408965512754617893054) (lf 6051252709085342334988) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15100813457) (lf 1144016568389681157) (lf 6789194542823244169252) (lf 15100813457)) (node (lf 127008023044291) (lf 9298239972726016966702) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 9298240002412830916708) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408175) (lf 8560027918612425900046) (lf 3408175) (lf 3408175)))) (node (node (node (lf 106501) (lf 3359079) (lf 1044931877552914452) (lf 106501)) (node (lf 12550774955) (lf 125353386246244) (lf 990910671452045372) (lf 12550774955)) (node (lf 16175079633) (lf 8053686326) (lf 16175079633) (lf 16175079633)) (node (lf 1958063) (lf 1022435873004388378) (lf 1958063) (lf 1958063))) (node (node (lf 11610988683) (lf 1026915282100977708) (lf 999900282412793878) (lf 11610988683)) (node (lf 11215841098488869093392) (lf 8412553061706957799468) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691900407449987383320) (lf 9371954898024021098554) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8121147447) (lf 1022425980218163268) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972893717) (lf 139650057412734) (lf 7305658338692754096160) (lf 5972893717)) (node (lf 1126002723126591642) (lf 1144009971319881774) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305049) (lf 1035945570093285462) (lf 15101305049) (lf 15101305049)) (node (lf 3416479) (lf 8560081960708442816524) (lf 3416479) (lf 3416479))) (node (node (lf 10773348921001831055364) (lf 8926462028) (lf 999895885439959078) (lf 10773348921001831055364)) (node (lf 14564270279) (lf 981886985428484154) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461608) (lf 124803965157388) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309881) (lf 104463134588942) (lf 3309881) (lf 3309881)))) (node (node (node (lf 57349) (lf 3506545) (lf 122059749982228) (lf 57349)) (node (lf 59927477755949) (lf 1144040758115811430) (lf 1044953873557291096) (lf 59927477755949)) (node (lf 14430134467) (lf 1144034160575987766) (lf 14430134467) (lf 14430134467)) (node (lf 16175177937) (lf 1044959918857977888) (lf 16175177937) (lf 16175177937))) (node (node (lf 2214731789) (lf 95666437718062) (lf 7969930271034297679894) (lf 2214731789)) (node (lf 8855234388183685070992) (lf 8855401020266358947884) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122610379350227) (lf 981902372551442508) (lf 122610379350227) (lf 122610379350227)) (node (lf 13872496543862660726840) (lf 138003609256028) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10404369013426299748362) (lf 8926462006) (lf 8560118000500578123808) (lf 10404369013426299748362)) (node (lf 12416589985) (lf 1080959575597350958) (lf 12416589985) (lf 12416589985)) (node (lf 57731139018789) (lf 1026940569861783642) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326221) (lf 104463134261262) (lf 3326221) (lf 3326221))) (node (node (lf 30239724216359) (lf 1080981567373705302) (lf 999917875672842278) (lf 30239724216359)) (node (lf 14698504331) (lf 139650057355340) (lf 14698504331) (lf 14698504331)) (node (lf 1958125) (lf 1044959917515800588) (lf 1958125) (lf 1958125)) (node (lf 3260741) (lf 8560226076996030562318) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1187973) (lf 3416479) (lf 6789122477532624715798) (lf 1187973)) (node (lf 1062946280693858444) (lf 1144052852877934716) (lf 1044957173300133968) (lf 1062946280693858444)) (node (lf 134155184308420) (lf 1135039055815114806) (lf 134155184308420) (lf 134155184308420)) (node (lf 679987) (lf 1022425978204897318) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252850316) (lf 12080037893) (lf 855775199000576026) (lf 7674638256168252850316)) (node (lf 134152768102578) (lf 8855464070661142249516) (lf 134152768102578) (lf 134152768102578)) (node (lf 1567320846489067596) (lf 123153356161100) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 114852565098911132447113276) (lf 720652908340871180) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14765260940) (lf 981886982274367546) (lf 7674737335355692335136) (lf 14765260940)) (node (lf 11953832472922519257092) (lf 8412724199592309817390) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 9298185957018279116896) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211553) (lf 6789095451536813932558) (lf 3211553) (lf 3211553))) (node (node (lf 1035923583015338118) (lf 1135026961187028997) (lf 999917876343930928) (lf 1035923583015338118)) (node (lf 14027415695) (lf 1080987067951743072) (lf 14027415695) (lf 14027415695)) (node (lf 7584194661) (lf 124804636262420) (lf 7584194661) (lf 7584194661)) (node (lf 3162451) (lf 122055857192980) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335429) (lf 3342685) (lf 122056796831764) (lf 1335429)) (node (lf 15637815465) (lf 1144037459110920197) (lf 107764890763324) (lf 15637815465)) (node (lf 53331750395977) (lf 1008908577555300406) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584210991) (lf 1022431474689376278) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403045515) (lf 837764097616855084) (lf 6789194535126662774806) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 94563100704812) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798002144061571222) (lf 8265123232001670463546) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131109) (lf 15235268668) (lf 8121131109) (lf 8121131109))) (node (node (lf 118207768879251) (lf 126455917625349) (lf 999913476820959258) (lf 118207768879251)) (node (lf 33539064422427) (lf 1080962878293278766) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555800609) (lf 9298140915524447191126) (lf 53332555800609) (lf 53332555800609)) (node (lf 16980517089) (lf 7674566187574735667212) (lf 16980517089) (lf 16980517089))) (node (node (lf 87650737709102135901454371) (lf 117656670355532) (lf 8560081973902582349860) (lf 87650737709102135901454371)) (node (lf 4899528773) (lf 9372080992216517935150) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227497) (lf 9372081021903331885156) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211569) (lf 855780695753490446) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1155205) (lf 3539303) (lf 1044936275599491092) (lf 1155205)) (node (lf 11745452171) (lf 1144039658604183652) (lf 1044956066809086012) (lf 11745452171)) (node (lf 1728595) (lf 1008923970718318646) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 1022408385615937568) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3154255887) (lf 1080958477495304236) (lf 122055857504278) (lf 3154255887)) (node (lf 11216124826914795094032) (lf 9371783753541599313964) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101272265) (lf 9298185936127558189114) (lf 15101272265) (lf 15101272265)) (node (lf 7986798647) (lf 1044959921273897028) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780631) (lf 8926101558) (lf 8560036935707285307424) (lf 10805780631)) (node (lf 173731159187514) (lf 8264979110216524578862) (lf 173731159187514) (lf 173731159187514)) (node (lf 123709622460577) (lf 9372026971011221946454) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 122055186415628) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565667) (lf 139646903238732) (lf 104464745201702) (lf 125905692565667)) (node (lf 15638012101) (lf 1080966177230815290) (lf 15638012101) (lf 15638012101)) (node (lf 1080992018976014504) (lf 1022408384273760268) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3473723) (lf 936853185627815950) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598023) (lf 3506547) (lf 127558247841812) (lf 598023)) (node (lf 97318390292645) (lf 1135039055815114757) (lf 8560181070686570725444) (lf 97318390292645)) (node (lf 14832836819) (lf 1135030259721961526) (lf 14832836819) (lf 14832836819)) (node (lf 16175145137) (lf 124805576097828) (lf 16175145137) (lf 16175145137))) (node (node (lf 5436088337) (lf 1008901983103090734) (lf 999917874599100438) (lf 5436088337)) (node (lf 3959840803) (lf 8412697176895033917484) (lf 3959840803) (lf 3959840803)) (node (lf 9224371956933029675210) (lf 117655797940300) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007707) (lf 5534662810227242549260) (lf 1007707) (lf 1007707))) (node (node (lf 14698111115) (lf 138546787041287) (lf 990879885126238240) (lf 14698111115)) (node (lf 104465954111648) (lf 8043744282121173909550) (lf 104465954111648) (lf 104465954111648)) (node (lf 107598678076771388835266596) (lf 1035947769116541018) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195157) (lf 5903633721598635327502) (lf 3195157) (lf 3195157))) (node (node (lf 56628003266595) (lf 1144031962157006934) (lf 7969822198936891752496) (lf 56628003266595)) (node (lf 51132727140421) (lf 117659824750678) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941675) (lf 1022407284896333838) (lf 1941675) (lf 1941675)) (node (lf 3211591) (lf 8560280120191559106574) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1253521) (lf 3539325) (lf 7969714098252183502870) (lf 1253521)) (node (lf 11142328842871013457958) (lf 7895990184446622285868) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12618104419557713788998) (lf 1144052852273938486) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007267) (lf 1044959919260631078) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 12080218117) (lf 855780696558796826) (lf 1812127763)) (node (lf 31339772796967) (lf 8855473077860397006892) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810651) (lf 1080989262411497548) (lf 1810651) (lf 1810651)) (node (lf 2089087) (lf 936825693675880460) (lf 2089087) (lf 2089087))) (node (node (lf 1812127759) (lf 1008908580172857402) (lf 8560181050895361425440) (lf 1812127759)) (node (lf 15369543875) (lf 9298167915131978907694) (lf 15369543875) (lf 15369543875)) (node (lf 128108608413863) (lf 9298194964217533874272) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424547) (lf 6125039686479826386958) (lf 3424547) (lf 3424547))) (node (node (lf 3825541159) (lf 1144034161046044762) (lf 104465953161272) (lf 3825541159)) (node (lf 16040845521) (lf 1035953270701211748) (lf 16040845521) (lf 16040845521)) (node (lf 8389501029) (lf 124806381305876) (lf 8389501029) (lf 8389501029)) (node (lf 3408215) (lf 936833390257324052) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286727) (lf 3227993) (lf 792721498568917012) (lf 286727)) (node (lf 3825606697) (lf 1035951066443415557) (lf 122058542874680) (lf 3825606697)) (node (lf 14966939791) (lf 1080990366486626406) (lf 14966939791) (lf 14966939791)) (node (lf 7315497005) (lf 124807857881108) (lf 7315497005) (lf 7315497005))) (node (node (lf 1646761) (lf 3473791) (lf 999889287296352278) (lf 1646761)) (node (lf 97318524510375) (lf 98967589847084) (lf 97318524510375) (lf 97318524510375)) (node (lf 135804653084887) (lf 1035930175722324026) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 124809469362224) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 117659824873558) (lf 999900282681229338) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 9372026947921477763116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2072797) (lf 126451891093580) (lf 2072797) (lf 2072797)) (node (lf 1720444884832141422) (lf 6493929530858903093260) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1318945) (lf 1080966174210916410) (lf 8560262115688654241824) (lf 1318945)) (node (lf 56630687883331) (lf 9298185929530488422446) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076843046387410583718) (lf 1144037459111116896) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309861) (lf 7674566188674247294990) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3490145) (lf 828759092217905172) (lf 1204363)) (node (lf 3020251171) (lf 1035953267547095140) (lf 14899724348) (lf 3020251171)) (node (lf 62128917192777) (lf 1144016568389681206) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974511) (lf 1044959918186889238) (lf 1974511) (lf 1974511))) (node (node (lf 7453250302387237781643) (lf 981879285692973100) (lf 7969786155846221561878) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1035922479140749356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526963769431) (lf 9298140900131284402234) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007269) (lf 127558583386172) (lf 2007269) (lf 2007269))) (node (node (lf 1253401) (lf 12080685176) (lf 7231862355198526914592) (lf 1253401)) (node (lf 11585104749883086422042) (lf 963865983540707374) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401323032608) (lf 1008923972329013334) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3162371) (lf 999889286625263628) (lf 3162371) (lf 3162371))) (node (node (lf 12013854883) (lf 125353251864652) (lf 936853187104210980) (lf 12013854883)) (node (lf 5973286981) (lf 125356405981238) (lf 5973286981) (lf 5973286981)) (node (lf 108807751456828358694338600) (lf 1144040757646000230) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424567) (lf 999895883829346318) (lf 3424567) (lf 3424567)))) (node (node (node (lf 188423) (lf 3506539) (lf 14898659348) (lf 188423)) (node (lf 26941055131685) (lf 126451891093509) (lf 122059079794758) (lf 26941055131685)) (node (lf 6107586579) (lf 1135024762163740726) (lf 6107586579) (lf 6107586579)) (node (lf 16175194345) (lf 124807321747488) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745222795) (lf 1135001672419213319) (lf 990896381693231126) (lf 11745222795)) (node (lf 11879702673) (lf 1080958476085723180) (lf 11879702673) (lf 11879702673)) (node (lf 51133398278171) (lf 9371981919621785370682) (lf 51133398278171) (lf 51133398278171)) (node (lf 139654554501334) (lf 1022435876628267088) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 14564139161) (lf 123154228576310) (lf 8117360113933724549152) (lf 14564139161)) (node (lf 140200551866543) (lf 9297996778346138517550) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 8486511200076538052698) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 8560226075896518934540) (lf 3260681) (lf 3260681))) (node (node (lf 125906229502117) (lf 1008923973335646294) (lf 122058542727206) (lf 125906229502117)) (node (lf 5167996995) (lf 119858847760460) (lf 5167996995) (lf 5167996995)) (node (lf 909411) (lf 1022424876948422668) (lf 909411) (lf 909411)) (node (lf 3277117) (lf 7674728318260832927758) (lf 3277117) (lf 3277117)))) (node (node (node (lf 598041) (lf 3449251) (lf 7231817313704694988822) (lf 598041)) (node (lf 130304007577741) (lf 1144046255673950320) (lf 7969930297422576746566) (lf 130304007577741)) (node (lf 16443449541) (lf 1135032458745249846) (lf 16443449541) (lf 16443449541)) (node (lf 958563) (lf 124809469263908) (lf 958563) (lf 958563))) (node (node (lf 14026940559) (lf 1080959577006932014) (lf 6493974574551758274586) (lf 14026940559)) (node (lf 12550824099) (lf 8412724198492798189612) (lf 12550824099) (lf 12550824099)) (node (lf 1810525) (lf 1080983764853276748) (lf 1810525) (lf 1810525)) (node (lf 2056379) (lf 639588116927201292) (lf 2056379) (lf 2056379))) (node (node (lf 14832328845) (lf 102263507484730) (lf 990896382364319776) (lf 14832328845)) (node (lf 13356277955) (lf 9298122879135705120814) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 9372026973210245202010) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162391) (lf 855766402102116366) (lf 3162391) (lf 3162391))) (node (node (lf 96218610196643) (lf 1035947770123173978) (lf 122057602334768) (lf 96218610196643)) (node (lf 100344237589254090412032012) (lf 1035947773143072858) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1859787) (lf 1022424877082640398) (lf 1859787) (lf 1859787)) (node (lf 3457357) (lf 747680004065902612) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 882793492458504212) (lf 548875)) (node (lf 11879653543) (lf 1080987064931844192) (lf 999913478834225208) (lf 11879653543)) (node (lf 1071978771065159878) (lf 131953475911792) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16980484325) (lf 127558583386132) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812045835) (lf 119855827861509) (lf 747680005542428694) (lf 1812045835)) (node (lf 131403519221927) (lf 1026919682630516780) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804250415255) (lf 1144016568389828666) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056371) (lf 124807321944120) (lf 2056371) (lf 2056371))) (node (node (lf 151734014066692) (lf 119858848129114) (lf 882809990904578074) (lf 151734014066692)) (node (lf 1405154423445192728) (lf 98967723884590) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14967070935) (lf 138546787582028) (lf 14967070935) (lf 14967070935)) (node (lf 17114718431) (lf 8559964867118130970636) (lf 17114718431) (lf 17114718431))) (node (node (lf 1319065) (lf 1135009369605242938) (lf 855775199671664676) (lf 1319065)) (node (lf 127008023060679) (lf 9298194936729743179822) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 9298194966416557129828) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457325) (lf 738668408241160206) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3424613) (lf 972874282441244692) (lf 1597587)) (node (lf 3959775243) (lf 125352379449349) (lf 990906273405468732) (lf 3959775243)) (node (lf 12396716473473078722576) (lf 125351037075510) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16040911023) (lf 124807321698330) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797105876965343236) (lf 1026915279751708677) (lf 855785094336938006) (lf 9887797105876965343236)) (node (lf 62125695688721) (lf 1144008871808253996) (lf 62125695688721) (lf 62125695688721)) (node (lf 12691792317210438467608) (lf 8855446063959214129210) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523817079) (lf 15235530942) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893719) (lf 138550545711111) (lf 6494001599448057430048) (lf 5972893719)) (node (lf 1126004372998078634) (lf 1080959575597170734) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101321433) (lf 8855464093750886432854) (lf 15101321433) (lf 15101321433)) (node (lf 3293443) (lf 855780695619272716) (lf 3293443) (lf 3293443))) (node (node (lf 55528357404707) (lf 131950321729612) (lf 999920074561912868) (lf 55528357404707)) (node (lf 7047159881) (lf 139650057355318) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388489) (lf 9372081028500401651824) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211577) (lf 7674674275065304383502) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1237127) (lf 3441009) (lf 127556100358164) (lf 1237127)) (node (lf 33538393350181) (lf 1135033558861054054) (lf 1044949475510779984) (lf 33538393350181)) (node (lf 1728707) (lf 1080983764853276726) (lf 1728707) (lf 1728707)) (node (lf 16175177961) (lf 1022435873407041568) (lf 16175177961) (lf 16175177961))) (node (node (lf 2214731791) (lf 98967724548142) (lf 7674737329858134196246) (lf 2214731791)) (node (lf 16174686381) (lf 8265105209906579554348) (lf 16174686381) (lf 16174686381)) (node (lf 12765696388745191309338) (lf 1135009369001230394) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 13872496543863466164280) (lf 124809469689944) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959644171) (lf 131948911968261) (lf 7674674284960909033504) (lf 3959644171)) (node (lf 1564857) (lf 1008901980485681198) (lf 1564857) (lf 1564857)) (node (lf 1859779) (lf 9371954915616207143002) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 720654007852498958) (lf 3244301) (lf 3244301))) (node (node (lf 8412526040113556504708) (lf 1035945568885194757) (lf 8117504232420335550502) (lf 8412526040113556504708)) (node (lf 1794251) (lf 131953475846220) (lf 1794251) (lf 1794251)) (node (lf 811051) (lf 122055186735116) (lf 811051) (lf 811051)) (node (lf 3547567) (lf 8560181040999756775438) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253511) (lf 3219847) (lf 6051252714582900473878) (lf 1253511)) (node (lf 8707655931444491223180) (lf 139646903238776) (lf 8560262142076933308496) (lf 8707655931444491223180)) (node (lf 134155184308434) (lf 1135033558256894006) (lf 134155184308434) (lf 134155184308434)) (node (lf 974899) (lf 124805710315558) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 1135002772669693998) (lf 999887088541499418) (lf 11879587985)) (node (lf 134702591025317) (lf 9298167914032467279916) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725987057741) (lf 1026943867054456908) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020088513050675347516) (lf 999877191997177868) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14765260954) (lf 963872583764852794) (lf 7674728328156437577760) (lf 14765260954)) (node (lf 8338874188302428700867) (lf 981880384332185646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 8486529217773582450784) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490079) (lf 999881590177972238) (lf 3490079) (lf 3490079))) (node (node (lf 8486285992611741450374) (lf 1080983766396960858) (lf 7674737344151785357360) (lf 8486285992611741450374)) (node (lf 100344827939109294114897932) (lf 1144034164200161370) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1663147) (lf 124809469083662) (lf 1663147) (lf 1663147)) (node (lf 3244369) (lf 104463671148564) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 1044923081459761172) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 123154362990688) (lf 999920075904090168) (lf 12416524453)) (node (lf 1071978771065127054) (lf 139650057355384) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1957999) (lf 124804636573718) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 98967590314028) (lf 7674593214670058078230) (lf 10403029131)) (node (lf 105015105904783) (lf 1135006073687605292) (lf 105015105904783) (lf 105015105904783)) (node (lf 135804653068439) (lf 8855401027962940342330) (lf 135804653068439) (lf 135804653068439)) (node (lf 9224480056518695862450) (lf 1022435875017654328) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5838659603) (lf 125356405981189) (lf 122058542628890) (lf 5838659603)) (node (lf 101716906541208) (lf 981883686490947630) (lf 101716906541208) (lf 101716906541208)) (node (lf 1144037465621479638) (lf 8486484176279750525014) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2089213) (lf 6493974566855176880140) (lf 2089213) (lf 2089213))) (node (node (lf 1843361) (lf 1144016568860000314) (lf 855780697229885476) (lf 1843361)) (node (lf 15503909063) (lf 9372026949020989390894) (lf 15503909063) (lf 15503909063)) (node (lf 62129454243881) (lf 9372026978707803340900) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440943) (lf 855775198195269646) (lf 3440943) (lf 3440943)))) (node (node (node (lf 172037) (lf 3408231) (lf 936849882931986452) (lf 172037)) (node (lf 11611234443) (lf 1135032458745249797) (lf 122060286918716) (lf 11611234443)) (node (lf 15101206673) (lf 138546787221558) (lf 15101206673) (lf 15101206673)) (node (lf 1974385) (lf 138003608715290) (lf 1974385) (lf 1974385))) (node (node (lf 11611021453) (lf 1035922479140667397) (lf 8560117995003019984918) (lf 11611021453)) (node (lf 11216124826914795126824) (lf 8486340038001930223660) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15101272279) (lf 8486529196882861523002) (lf 15101272279) (lf 15101272279)) (node (lf 8523800679) (lf 1022431477776384068) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825475609) (lf 139650057355271) (lf 7674593220167616217120) (lf 3825475609)) (node (lf 9224227823600260169882) (lf 837765193303277614) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305041) (lf 9298194958719975735382) (lf 15101305041) (lf 15101305041)) (node (lf 3449251) (lf 7674674273965792755724) (lf 3449251) (lf 3449251))) (node (node (lf 10773348923201055662084) (lf 9060679756) (lf 8560081975002093977638) (lf 10773348923201055662084)) (node (lf 15638012103) (lf 1008908583192756282) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 1022399588180606988) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359035) (lf 122055320633358) (lf 3359035) (lf 3359035)))) (node (node (node (lf 139271) (lf 3359091) (lf 1044949469739221012) (lf 139271)) (node (lf 33538124849165) (lf 1144040758250029158) (lf 122060556189788) (lf 33538124849165)) (node (lf 14430134419) (lf 1026943867054456886) (lf 14430134419) (lf 14430134419)) (node (lf 16175177905) (lf 1022408385884373028) (lf 16175177905) (lf 16175177905))) (node (node (lf 3288473613) (lf 95666571935790) (lf 8117504223624242528278) (lf 3288473613)) (node (lf 1466419) (lf 963864886311043116) (lf 1466419) (lf 1466419)) (node (lf 122610379350171) (lf 1008923970718318668) (lf 122610379350171) (lf 122610379350171)) (node (lf 13872496542763149099064) (lf 127558584352872) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12550627475) (lf 9060679734) (lf 104464342548512) (lf 12550627475)) (node (lf 1515697) (lf 95665565302830) (lf 1515697) (lf 1515697)) (node (lf 107598678076773038304280644) (lf 9298185953719744233562) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 936826793187508238) (lf 3162383) (lf 3162383))) (node (node (lf 56628003282983) (lf 117656670634070) (lf 999920074696130598) (lf 56628003282983)) (node (lf 51132727140427) (lf 981902378591273046) (lf 51132727140427) (lf 51132727140427)) (node (lf 1941731) (lf 1022399588314824718) (lf 1941731) (lf 1941731)) (node (lf 3293509) (lf 999917874062229518) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1253509) (lf 3441021) (lf 855771900197208086) (lf 1253509)) (node (lf 1433647) (lf 810743601981407276) (lf 999920078051573848) (lf 1433647)) (node (lf 1761367) (lf 1144046255204073526) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 1022431475763118118) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 12080685110) (lf 999890387076431898) (lf 1204243)) (node (lf 1098979476296319140) (lf 1026915281094344748) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101305051) (lf 1135030259721961548) (lf 15101305051) (lf 15101305051)) (node (lf 16980549869) (lf 738667307118788620) (lf 16980549869) (lf 16980549869))) (node (node (lf 2214813719) (lf 981886979388424199) (lf 7969885240535582031904) (lf 2214813719)) (node (lf 11953940559313576148996) (lf 8486511175887282241582) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 9371972933313251541088) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244321) (lf 855768601125404686) (lf 3244321) (lf 3244321))) (node (node (lf 1384489) (lf 1135026961791287386) (lf 8560262124484747264048) (lf 1384489)) (node (lf 14966988999) (lf 123157382889568) (lf 14966988999) (lf 14966988999)) (node (lf 8389533805) (lf 124805307432980) (lf 8389533805) (lf 8389533805)) (node (lf 3227987) (lf 1044917583901540372) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1044925280483049492) (lf 1138823)) (node (lf 15637881001) (lf 1144037459580928096) (lf 108864402407484) (lf 15637881001)) (node (lf 62127843418185) (lf 1026922976333217846) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735143) (lf 1130517865746268182) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476787339) (lf 94566926090284) (lf 792716001816215574) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 963864884029079596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076770979996205891734) (lf 8412697184591615311930) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566565) (lf 124807723647036) (lf 8389566565) (lf 8389566565))) (node (node (lf 83573018345606) (lf 126455917879398) (lf 999917874867535898) (lf 83573018345606)) (node (lf 11585104750433446281258) (lf 98967724425262) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332555735073) (lf 9371927891819419615318) (lf 53332555735073) (lf 53332555735073)) (node (lf 2072817) (lf 999887087601975308) (lf 2072817) (lf 2072817))) (node (node (lf 11208532131) (lf 117656804573260) (lf 8560118002699601379364) (lf 11208532131)) (node (lf 5436416071) (lf 102266661453878) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738633) (lf 1080990362460094566) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244337) (lf 7231916388498450808846) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1351813) (lf 3309929) (lf 12751175700) (lf 1351813)) (node (lf 12550758563) (lf 1144039658738401380) (lf 936856487383924804) (lf 12550758563)) (node (lf 6107619411) (lf 1026938369496236086) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992432) (lf 792721501991600160) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3154239499) (lf 1080958476085460999) (lf 1044917583901851670) (lf 3154239499)) (node (lf 11216124826914660876304) (lf 963864884029259820) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101272217) (lf 9371972912422530613306) (lf 15101272217) (lf 15101272217)) (node (lf 7986667575) (lf 1022431477910601798) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393367) (lf 9060319286) (lf 6789194540624220913696) (lf 12416393367)) (node (lf 173731159187500) (lf 8412553062806469427246) (lf 173731159187500) (lf 173731159187500)) (node (lf 15101272225) (lf 1135024762164019286) (lf 15101272225) (lf 15101272225)) (node (lf 3383707) (lf 1044912086343712780) (lf 3383707) (lf 3383707))) (node (node (lf 125906229436579) (lf 139647037456460) (lf 122056931246118) (lf 125906229436579)) (node (lf 14564335817) (lf 102266661961786) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 1022413881831981068) (lf 909421) (lf 909421)) (node (lf 3506491) (lf 972881982646845454) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204817) (lf 3252619) (lf 6051225692985136201750) (lf 204817)) (node (lf 97318390292621) (lf 1135039056419192944) (lf 7969930296323065118788) (lf 97318390292621)) (node (lf 14564352197) (lf 1144037459110920246) (lf 14564352197) (lf 14564352197)) (node (lf 132506789224625) (lf 124807321780260) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436219409) (lf 1026916381478387758) (lf 8560262110191096102934) (lf 5436219409)) (node (lf 3959840787) (lf 8855419034664868462636) (lf 3959840787) (lf 3959840787)) (node (lf 9224371956933029675162) (lf 1135024762163740748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007675) (lf 5903597691702104670220) (lf 1007675) (lf 1007675))) (node (node (lf 14698373275) (lf 138547525812278) (lf 122056528592928) (lf 14698373275)) (node (lf 1597507) (lf 8265105211006091182126) (lf 1597507) (lf 1597507)) (node (lf 130307766132933) (lf 9298194960918998990938) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227925) (lf 6051207674188580175886) (lf 3227925) (lf 3227925))) (node (node (lf 56628540137507) (lf 1008926172358901850) (lf 999900284157624368) (lf 56628540137507)) (node (lf 44535388872717) (lf 1135024765922148438) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958115) (lf 1022408384407977998) (lf 1958115) (lf 1958115)) (node (lf 3293511) (lf 1044957168870948878) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1384593) (lf 3359103) (lf 8117288050842128351254) (lf 1384593)) (node (lf 91277957880799342247591950) (lf 8412499018511429255212) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12618104419557713788950) (lf 963872580610654266) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007251) (lf 1022418282294476848) (lf 2007251) (lf 2007251))) (node (node (lf 5570256915) (lf 12080685132) (lf 7674638252865355120666) (lf 5570256915)) (node (lf 31339772698647) (lf 1035922480349102124) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353243) (lf 125352379449420) (lf 16980353243) (lf 16980353243)) (node (lf 1720444884832141422) (lf 122055186087948) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 157232310468630) (lf 1026922978548154426) (lf 7969930276531855818784) (lf 157232310468630)) (node (lf 15369576645) (lf 9371954891426951331886) (lf 15369576645) (lf 15369576645)) (node (lf 131407143297191) (lf 1080987063925211232) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178789) (lf 6493974567954688507918) (lf 3178789) (lf 3178789))) (node (node (lf 7046766631) (lf 1144034161180262490) (lf 936849882932019256) (lf 7046766631)) (node (lf 14966988943) (lf 1080989266974998628) (lf 14966988943) (lf 14966988943)) (node (lf 7315693645) (lf 124806918242324) (lf 7315693645) (lf 7315693645)) (node (lf 3424599) (lf 122056125661204) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p39750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc4107823b0546031c019880b0e6e2214380480b879a151c41c85770af216341c18c0106fa0dba3cdc6b70dce074c197873d8c361b6c111823504762a5458f82ab261e1c02398c1a703e9131611d82a28963134c0a5833684ff079c0e98249152a0894155864104fe106c05d84128493152c30892ee83cf079c60a82490c062f4214dd31310fd09262ea85df2646084c10681e7182a1cf43188c17265a1b6410781f70c2e17942f185e103a61c0443f8883110a1cfc39a873710e2210c42c87a70dde1bb4273826d152a0ce45df93211802151414d82d70d2a19dc5d58301060e04b418887b50e62202c1248beb02be138a124c6d9098a13ac21f85d317ee2f742588249049612dc8cc429b8baa177c2f085e52646084c10681e7182a1b6439e86170c62305c996870110fe1cfc43886ef041e09b454a8339177e221c39c879903a60cbc14d8b1f265e4c7239ec6990d3e15ac60041e98e7a1e6a0f3c1e7125218b431a81f483cf4c7499181e7163e2eac0f48c090d7a0834109931b1802151430b81d326664cd42bb87978f2e4cde4338838a66b4c8c30b85e50baa074c997917315294cbe11282ab04f94c8e9979322a667162c2c6931b18014cc62f285e1065d4a4e94985d2a65f09dc494862d03e54cb635d8baaa61f4c3c13e532b8ba6204c4298844a6530b3c136532785b20c7a992c22b05b20c9a991c635163d4c86353856aa63f18c460b531b8bbe175498d531d8c4e303a37fc6db0dfd4c6e350856aa633132c1f5880d11021f8a98bc36f00654c564069313910221c2988c8530f314c3e3cc8853110d4c360f6862f03e14c2e02881ed0c5e4b6a984c8490e8d0bee01f820d033e0732178c2f10d020bea983c051041e0a2c0f653058eba21bc3ba530385c20cba980c6890d2a1262906d20d03fa472a97fd2ff227e082c8a552ff840e08248aa52fda5fa461c1d6917ea5fb0ebc1d59182a5f7067c0e581c90d520bd297cc19f03954bde35582f4a5eb0144118823303dd4bc62a5854f070145ce107820d04d945be9789173074a460a8b6d16d073e0e748b7516da2ea0e948b652f3a5e645f41ce9172a5e70e8c1d4916ca5e30eb41d4916ea5df1b9c11a85f0a5db07ec104913ca5d708241029120a5d301441088088a5cf081c187449390de1e72248c49309221a5a972c053076e0222971c71322914b862a686e30d821a5a96fc34f06ae450296ec3c10cb616ea3c0c86f0f014b6e1068051033e07c296cc28b25af014410781f28fb721b43ed476b864e06143dc88750ed54b5636c87b70f7e1cfc39d8871102a133426786690b861bd2969c6db0d761c1a968c85b10ce1eea954c44d09ee1b9428492a8a59f18d420c52cd91021eda965c6db05b21aec19392870e014b269598522a58f220441052c58e6a220a93dd27b09c94b0e90e8f3907be488294fc6e7253d4b0629286d1030e0c241ae52bf8c2609c295ec2e105f14aee1e784e08ad3152c2b452b986620ccc34085dd0df54ade0a5816e86370c6c6cf52b582a60c9a959d28b10414ac617082f4a55f04640bf52ad8c261bea955c6e508a6143c954c3cf09b94a9637284530a1e0f3c272529d8db61c0c38286650b7e1bba943c8831b1721d43dc431ba54a368418d869d1b16183c34c92858dc231ae28386fa86370c6c66092a51b421b8460382e10d4a4a142ee8335250e31aa942d2a51b421b8428c86fb250a13fc6ad4c6b82be356a18dcda30d5e1b6c38188830e6a1ee49528da10dc20c6c635814b064608a457e8c070c261a9437d84e7253931ae6d186af0db61c0c44187350f724a946d092a918d60c82954c6e102a6356c27f92ab0df6176c22684e28637368c35786db0e06220c39a8859254a368437092a902960c6c0a98d5b09fe4aac37d85db0c1e138c6c5843d0a8a19da955c6e10cfe0f3c27152a99b461abc36d870311061cd43dc92a51b424aac94e92a9180d4a764418735101e13fc682929d1ab54aa635286e11b461b6c95452ab9b461abc36d870311061cd43dc92a51b421b8427386a325531bec3098afd04520c9c635c2d918d54a9695284ef1a094a966d186af0db64a94438873f10fe1c0a953c6e7065d4a9634d8da30db61bb43018d04a5470ef42dd52a18db62034407873f0e6a21c444186ed0b7e1bfa94fc23506654a1e9438d04a537054c11584cd0cea0c9a943c51909d2368c36d86af0e06220c39a880f0792133c0a98cc1250b35e46d186af0dce1b6c3929285250e0d0438188830e6a203c94d833502963414274929d8792133a94dcda30d5e2e2c37385dd046a2bf460386a50df6139c68292998db61c0c4418735101e0f2430392970ce2132a943c6e7250e0cba94bc6db0c46089438092958ba6220c949c87510854a4634d86030ddd4a3e17381f0a51b1b740a98322a517220443f52878bba1b9c94384e709d64a246d052878dce0cc40a5823515fa179436e92871b42181494688710e7e2034267928b09994a3630286ed0d36367a945c5c90dba10fc334866d1a661bb4438873f10fe1bfc6d186c30a2a1c52943c6e70662052c36e9287099e0f2468252898d461bea943c23b1716203c39a8883250e1c5c6d152878c461bfc3578d9ea50b0b8460352838d761c0a940c15f24ff138c34a8334a4fb138c93dc45908b600ca2dac4fb09b916ce2d980870b69) (ReplayFast.packedGroup 6 0x1c129bec4e70dce4dbc9448c14a67f139c0b74799877a022239cd38b17d6188c36d870526fe4df431186db0e0a220c39a884327162fac373938d0df619f434083350bca08d454a87210db6188c38288870e721e6437e84c90a2e1c7c607932f267e2eaa9c6c5f30c26183c5e88a9518020f2411285450ba54df69be850718294df631186db0e0a4e2c9be8beaa71724a449384fd26471b9c93e833524fe0b9c17493228ed321b43b45389a61201aa93ec6e70bde08fc120927ca70f1ddc3d8c85f0f614e1610c85ba8f6b207c3da5383887e11fa9c0c61b26c54dde42285d2a6eb18349b0c3cf26954aee314829e84ff1b9c34a82e705d209fc27245058dce137c34a8336899314145f5815f0a0a2fac26484f70a0a2fac37392baa55b1cd44394505a6ee305c9ba814b0dba13243739361046a0cd43408bab25064dfc28292aca6ff30549becbd110731b741e4860310714d8636e84c9152a2f441e486070e42305427688390a064d8492b537b8dce08ec1a08332a6f308ec2f853778e3613229bac4c90e361c8c3908c17181e30542fb861b26ea4d8e36e882726c64a029bac4c926e71c849b8cc1526df13b45e85349a6921ffa9b6c6810d2a11ba9b5c6e704760d1c319832f0d121c529b4c4d3181210fc2c186c517b94d9e252846ea6c7203437f873f0cca21c4376535f91022032940c6dd099e13342e49280a5731b74407887326bd46be36d87048993132437391af17d613fc0af84df09c219fc2ed86faa35f132495c86dd17a20f248d79363099e052c2838eaca6c71324407873511061c7c6078717182e186c38251af97a20f2436e84c925721b9c4939363099e052c35185070df648ec2ee86130c1e0cd454a82e7235d4d8e407873511064d861a18c1726bb4a0c5d551af839e46bc127835123f14ae65fb92b902be4d7295cc4e709922fdc37392b9066a1a5426f935d97d64c7e2748bd0a573139c2ee92889d5b1b9c95c44c989921b9c5fb8c15263e4d74494892706860d041a88353182e1c9458f8ead152a08d4306833504e21a4c17382e9016a00cc1e693578c4e4bba756cbab0d7605bc27e8beb25322f42264d31f182a2fdc94f8a950c0a3ab488b86e706660cc42f285ef04761a2434a84e5163e1c545d58beb182e13ac35d929724ae13249ab531f982a052c5fb936302be2fac41386d926c2185c382931ea6c330540a58bf726c6057c5f5882726c21b64373892917564a0c60b87150d862f749ad936582324322413c6d910fe220c39f873510e2203c9af473b8e76209a9b1c4eb09414d860a58c150db20d0c60b8341163e188c382887f11061cfc39a8871101e057c5f5935f899e13342e186690dd94d762778bd0a6b7040409253598d4611ba9abc23b163e188c27386dd0e0e220c39a880f09960f245e8533d8c0a4cf437f5355889e114401953538232078484853518dce0d0c38a534f8e362fda250c15f17d5126e250868709354d3631192d2a697189c2f8534990ce22129a3c3d1079a00ca9a2c6db0dda0a6c9a1c6db0d6e187c38045798a8e15e299fc1d303c24cfc60453418a9a18b499fc3970d8a162299ec29b0de54cee109820d0ad54ce62a6855103dd4cd639f88410ba51e562e9827d108621d43ca48158e762052999c4bf01114cb643a880ea6470f5413fc3d30065079e13f82fb033e249c10681c903ce092411a892903da1b9c1e883cd00660ba4962c341065d12c6962880e848f220c39a88430bf6174c1128b1f101e21fc39f884b10561b9c31f82470ab20d0433484b0a64316342bb531da66e2212940c66d0dfd1f9e2a7855100651e6e43c873d90a61f9a39bd32d0dfd09fe13f879b181215340f38737046a08ec54a92810e7a1ab435c8581072e2f7239ec1d30e794a0658f82ab0c36074c2c587928e6f153430d86db0dce079c0e9931d25020cbc16b868917561aec380887f110a1cfc39b884b0f4e18fc183858b26414a0630d82a90dce0cbc5d586bb0666052c0d3868905ae153436d81e703a624a4380888511121cdc39d87a70ede0c1c1809281061216041ae8213030e07b415180bb03014c869408580a63b17e45e85281872e04645ee51998c7e21cc43a884c84ff4cb413f480ba516212a3c9c5fb265e18fc3c985019102212a13fc79b181209fc600919917a217d42a2930f110e1ce43cc887f0e7e21c42a681e70a022fac4058a95046a17d436d86e70be2184c60a869f0dda139c940480b8c36202a280c6e7261e221c39c879911061cd4421854d0c361b6c0f381d30792174c11185f126363054309850115294c6e1e486db1071466698788870e721e642ed85ef0c36202c54a835104d9202e0e98501a65e466213fc6e7261e21fc39f884b0f36302430d86db04fe0f142ed83cf17a22fac2fc880b0b1618f42108bf70d4e20e460a85010df520e64418735101e21fc39f887109da1bb433484ca90171534405427fa61e221439b87ff0f4e074c13f8383072e2f745d58119060e19d4241479b8c36074c2a386b7261e221439b88390aee1e6c2c6854b18014c3e30d86fe8f371e6c35b85470c36074c2bb85790b1616341c18c01101609fe0f38249152a17ec30d86db0e0221fc443873f0e72212c3cc827f23330d0458f480b8bb64c823cdc6b70ae2186c36d81e703a624a4493879b0d261a5494781a705d2)) (q (ReplayFast.packedGroup 6 0x4c0e3739302a5f3083497c52dd843e4b720f6c05103d907be02881ee83e301440f841f580a207d21ccc05307311c56371871483e701440f941cb807e072a947c051251d138637284e089bf1b9426f43378dce0cda272c6e509c9137637284dc89c71b9427145b58dca16d20d5c55103550dbe2a7836e8b1315342c44121809e0482092c04f0249048e02781228193013406440b9807a02e208fc04f023d15ae2a5856a8adb152c2b645878a9a161a2c2c54d0b09160e2a685828b0315342c041c9807e07220e8c03f03a1073601f81cc839f00fc0e7438180820e02198c6e706610cce3738332866b1b9c19a456f8a9615ba37dc6e10df54f3636c93cca75f18349d7533980a24ce2978c04125e14a3619c815325aa4a329edc1770a491c9e3938016a7b3036c06f914e8143032404f80a10be14f5e34b810b23654f562f48241047e1a5c8ecc45508ae00ca8d9c5e90bce029c3f3509fa366476417f909ea7a705d40b7809701714f4630f8576a79f013402882a0a79b1b7436d8d6ca797014c24d47078c421adc38353c98aa217a40e6826ea78f1adc35c8d36a78b188c30f8b8ea72f00ac1e89396a787112c23850ed876a0eec1b74f89a1da41fc0be8f8890574a2c41553c18a8e188435e93c0a58b1a7c11593be90e74b1443953c183c215da9dfc6230e031b6438047978f2e09f29dec69f0bfa1bbe36c86ee8f1f214c3c753bb86120bc2378c6d90de14c4e21f84cc8e031bbc9898700a43b48a42aa921ca773135c0b053b78dbe08ac18f53b5859e09d29d9c44d08e54ec601f92bca75f00f401f82c3046209ba42dc867087a216a968d2d10ced4eb60fc8e7ca75718942c153a9889a13f4239480d901a22044108522a74f13a4286483190a620c29d2c61f0ae91d1642f874500d51fbe3f7806aa6e301ac9b881b0a74720bc43388768ecf04fc044414390da1d9a077c14301dd216643a88590ced1d1e3a3806aa74320143aec86f0eb91d362768cf889271d3424982bea73f01ac056938f0e85201e403885f273b1ddc0c6539b89da13ac4d253998282047a3d8c7b10f3d4e5e1cc84188f4f219c3d3539590ce216e42d8676a727217c403475790da1d5a9c8c3d90f794e3e437874c81df03bc044538d809a014c209538b8672225a9bfc0b704e1278e4f189e1011128165018a0501114dc63c087428e8f1d1c08688490ec14c26035930910111fbe3a2885f0fdd1e0e42f8782a6df28f451f8088a6d3039c044535d828e02229a7c2d305a20222993c2c3263f18a415152c78dc2141c94452b986461f042694475840206c2236c46d0cfe11d243fc6e50c620f3c38a868709b9211636e82d902a64ad426687c18f821f3c40b48418dbe4a0a41dc527258e203239fc6bf0e7d1ffe114822d03611ee643387fe8b6b11342da45018ba618f428088408f6f1f3c3e0473785820a7a382c2c105451bde3d483d990a620ea197c6df264d079e1978c1703ce2efc1ec8beb0dee303c306860b17a22a5460a8339045213b495c887111021edc94646f7865e305c30d86db0e0a2f444438853108a0cbc60b861b07b22fac0f38bbf0db617cc1e4931b182a183c3098c01152a151411485d287b30cbc60b81e7177e1b6c2f985db0bb20f6498f860f0c16184c37c86f71802303c5e88a950c3608a422684e3029621fc440882125521cdc5fb88830842148c43a84a50f720c9c23583230cd60dc49a7487f90fe1cda9a7c54510561f8c2ae825707dd4c7e60a832f182e079c5df83d9257221c4440931e8e0321fc3db86db0e0219bc18f531f90fe0cbc2508c168e071b6c38143d9889a176c27385d909ba14245fb83d9181e182c5e884ef18290f665fb85d909ce176c271814b065e305c0f38bbf0db617cc31b861b0e4a183c3098c0117a22a542a2842104521c1443f88871106220442988751056212c42287b90c82174c191832707b2093c335855c865f0cbc5f58513065e2fac2ed85d9089a13f426e44c9a59a21c2197c32f177e132438b8c15257221c4440880d17a24c5e1e4850ca5731b7c2f986ed0de61a7c19c8c010c222a5239ac43f0995143636f8153099d132638d931f17ed0cbe9ae8735182a2fac19784eb269d0cbe2ee84c90e261764197814b06650cbe2ee873517d6132428a8bdd087e14345fb85db26ba305436c87130be617642eb8929124e133495c880d10ea22043fe87e310e21bb43328333065e1c6434a810705ce303c5e88bab0792108408c83e509060dc40ad8383262d4d760f38717182d4b1643a88228e6b13240f38513182d079e0f3880f0e6a220c250c6db26b9079e9b881e7182a052c25081e7182a057c940d36f17d531ae1e785f08e7f046418344a189421ce64139280848f18d42f841e78e722c7c373823b258a079c373868118d5079e39c8b1f0476132437385d50bae176c2f9860b0c26183c5e88c0f152a300430d81e710862fac1e49371048e0cbc153829f0d120aa45d592d3081221fc2c4873f1812212c2c6863e848f052c2a281e70c361ce458f823b0db60ca45d592d31106091c39a858b0b1a203c9b453718e724dec58f48438dce057c27f927e8e731ce425086230db61b9c9b88c1526fe1cd44218507271a4a229bfc6230db64dfa9b8d3710e72052c9bec6230db6209c3825371a6e24df431186db271a210c39a937f9106) (q (ReplayFast.packedGroup 6 0x48ec61180db040e062419c830f0f620afaa01c4fd280551fe03e843aa807316463a842d189e500c392547d8d721c0aa01cc730d36500aa3dc6c30e29500e2738c3307924f9c9f0887118864d7c36184cf0a1a052c611834328061c52a3cc3cf09b951de3188414a8eb0d4438a54718a7651c4a39d0dd02f63f5aa38c5410a764612a37c13d023d51961a28714a8ab1d743a05453838e2ea6308856e9087170c376442d885a14244218ba90d461c92a12c5c50ab92ea6289842c92a7184c37d484392a631d4216942518ee113427d8c730d5e4b1c2ed85dd0c1e184c271884318c62aa40a58c230d3a08a43818885110620646c5832705ae2ea423782f5094a0c24368542592a651929f4c473028a0eec26049538dd210b42898724929f08d495347ef85c21a5a216cc4f27d210b4a37850b28aa310a216d3e9189e316421684eb28a510b69f494530dd21c949f48699189e5094431882318b2253c4a98c730a2a310c35993e3094e149429186d10d9a06240c583ad04161fbc21653e9989e4fa4a388c3309da51baa38cc4f27d21c6c63b8c730a16310c21f946d28df1c8463a546d8d5e1a6ca2753e9989e31649f4946d09d230caa36cc77189e30cc1e48c730e4a1abc28386fb0c262aa4a3684cf0a1a052c611937b25322cbaa36cc770d5e51ae40a88890e0551a644192ad0dd9519e2fe869f0dd94fa69f494658e2e31d29f4cc4f18e614549f48c42a7b711fc9ed84cca8c708d49815461847e517e1209354a8bb08fc12093550d2d516e0dd826ca8b31b141cb844b096e1262a2bc397081d515634c93e11865514e3518c74a8a30d049fa544fa542132c2e185c9289b1bb4a25c29b0dfd4d269a4847ea893208c4109447a55a4a2ca22c6ed0b7e1bfaa21d28b0996172437f54338b02161c2ea862f267650cc0f654418b161294366543f889a11aaa1ec29b0ddd50ee3178580a873068c0e4543782be4c8aa1ac6150be150ce0cf856aa86305dc23f4677900219daa17c62b0d820ed41e18580a85b18ac36085890b0250ae10985bca853112c23540c3847a030c1515427823e127aa12d2ad0dda17f43538c62a847084c0f6542190f61bb2a0fc50708d5507699684caa8370dd43ec806aa8331a742ab54178142104aa0ac6cd0fe22182a09c8150ced4fbe30793eea8230274064540fa55a218aa06c101281704fc08f54098d3a163c3675407846a0cd2a02c21f0b75500e2f28332a8030a8c152823903e14ffe3dc8810a7fb1e8c3a153fba7ee133a9fcc7430f460af29fbd3150de94fd611d92a6a7e70f3c22684fd09b94fc63538568a7df1a842b445b5879e16d29f6c4e907921cd29f5c4e927694fa69f18c32a7cf13bc9f2c6030dd94f8e34d93e18c0613b49e493dfa62a1bb29eec48509814f4639d8522a79310fc27693b58792132a9d2c21503a14e5e10e85b6a6ef0b341658088a67b040408f532f8792133a98dc7430f460afa98cc60309de4d12989c49b0932115c08f52fb88a6137296fc4a70d994ae61158326a56b08742dd527f817a49fa208c5e308214a361b38398a507163c366527f8e4e1cca93dc6df2571220636e931890eb1b6499e476b8dbe1daa437c2292519028602680a090db152c9e44867803e4e5a3c9c2ab0f252196372927a90bf00fc97d485d8bee4c6a42bc6e724fd214e36f92b490a3151c9e847078db61c1a424c5472749211e30693b481df086c077483f8db64c4a3ffc0390ffd1cd636e873488eb00e423a48358c3a4cba417c6db250520b61ac92de86471b7c19145578a8a155a2bac5470ae906ce01c81b2836b00e40da41b1807206c21bac03b06e90dde01d8376815b00d405640af806a02ba058c0350161046e023811a8183011406041e38092078a0f2c04903c9044601b811086f300ec1bc41b7807206da087c037021d043601b810c8717012c1c5438980960e222bbc5470aed067643a819c905321d441647f591021fd23f8c88110691cb6424872c8fab21243ea478590921e123a8c8490ea11e8642487a08fa721243f8474b90be1d2a395c85f0e551f3e42f87d28ebf217c3af47ad8f9e1eb23c8c7cf0f211dc63e78770900320a440047e990521fa23b7c8290edd207e4299376903b214c428474990ce1d2240cc86710c91f36433882e88931f3422447fb8f9a20723ecc7cd0fb11fce3e687f28fc31f343f047f9903e20fa3e4c81f0f911e8e40f87a28f1b207c3c64787903e1e1a394c86f0e511fde43788188f8721bc3e1477b90da1dea393c86d0e4d1e2e436878a8cef217433b47f590ae19da2e9c8470ba511263fd84488efb1fe4224477b8fea11223a5c7f7089106763bd819c8e931df40ce406b8e9601aa3a1c74900d51d063a1806a8e671d0403540178e66005a396c72d002d1cbe39780168e571cac00b47298e52005a990c6190a8e4c82407c153064219d436d83230ba219bc2e586ff110621d440784d2863f1b7c18f43278dbe0c9a190c6df06410c9636f83248ddb1b6437646f58db21bd2379c6d90de54a4636c9290899f1b7426744d38dba134a265c6dd0995133636e84cc89a31b7426845598a8a15622adc5450ab515762a2855ca1db153c8765399809e4e629d5c54d27554c9e118932690ff144c43f473180a21cc2985c20d26154c36028930ca5131b84944533b8a964cea9adc04f26b5) (ReplayFast.packedGroup 6 0x222443d91af0e0616fc33286ecaa0b53dc39c55038d5e528aa80c6ab0d2d210e2838842a9ef205c40a87b7111253daa7fc62d0d8a0e5c2c054fd878616f2421c4c3108553ee2e88326a9f3220c6c58852a9ef46bc38185cb0cde0c9aa7ac623235d53ce19f87c90e5d53c63589394a9df08ac42954ed8456205c3db8852a9d708c413854e984620a8aa73c2a9030e0d72a72c0d5016153460a98324a997180ca6554a58bfa181457a5365838e0be298bc16520192cbe31585889087139c21688431aca529466582d902a62cbc6d79317099e17442e48853250e4b4a98bc2d929a12cbe4218d65294a332c0a9842d165e4c5c1a29465222e1b0c9ad93651a754c5e66581530dba139c5ca93250f7e342c40a9316a94b210c5979485085a0d0c31887150d86529469d54c98962133a421d485165e210ca58842d19461c6c6b18d4929ca53245b654e5885a0d14a3286c31a32046425394e3a192525c92954c99ac61a6c38d8d490dc60b644f789eb0db208ac67393e710ee21c43d392cd264a0c7c0a583390c622fa456f86ab29921c5436186c11a32356ca67c1e10e7d53261a9834f02d60bd4178826104d21a4c17182e529874d1c2f854b1885a210c59794b11ace140ca6754b1885a0d0c31887150d863464a52d4b726c9528e376829b0e054f569ea83349087210ca42c5030e49515e3628696a7ff18b4a2b4b798d5215a2422c5cd0995210e2168843108a1c6ca6d84e7181e1a6c5bc8871259a4d7c9ff815317794ffe26785d107920c9c6444b79a94a1bb43018cf2908b10b45978343108a535c38d84e7296e530c34d86310e2a1a249538331046a052ca584845965e0d0ca424843965e139c216871b2992210c4228277068a519433c868916f2054c437911702ce05947a0904d05ea45a406a813102220d5c3b091ed0f420aea5bcccaf1992325c9ff8c88908b535c36c84e72945210ea648b2f085a1b0ca4184e70d86519438d86d9069e0d4c38894e302a62de41159325108a1efc3db8669102a21f442184cea9c71aac2738caf130a261c664869b1912529417a8603079221e443882e305ca1cf49af84cf02964d1c0b580a907d6106c20784150722538604a8032a8cb18cca3254c9965e1c6c273842d06860b8498183310bca08d40a587150d5a1b0ca5b94c30d3652c6a648811102a1ee443d94b129b3181437654c3a6ca34e2a58cad515d652c458154bd8d7a1ad46cf54a3a986528c36c84e729c2205c3db94d929c6054c99294bd0d362e4aa71ccaf094e3322a51c6d909ce528ca7094c38cd210fc64b94d929861edc43e86eca9c3139c26584cd0792054c64454a39022205c3dc87b729465362597c503165d537e3118b8aa9bb0d04a6054db85b22ef2a6ccc9716c6054c99254d78d7e1ad469c53f78c064fdaa6ad2a10e71534e1708334a9a3205c40a87b71112214c2e592d2a99f35244178883255a358c34d93e719cd53360e3856a965f2cbc39254cb8c0a2b1a98ed31d278152be36285828def1bdc18054ab85c20cc2a53c8270e05526e2e884ce965f1c4c387870b085a2cbc6a48d651ac6339c35a869b27ce21dc3d387b91032526c5b694a719460b6428a8d190232129c240873f0d9a0e0c2b994aaa95b1aac23854a7a9822fa2a4dc6b5295a19d428a8d190232129c23f4b2f965e342c6c08dab27fe145469d53ff8d6a046421f84a727fe4fb2a2ec24106652cbe389870f09ce2cbca2e8caf19e635fc0a9860307921a6ca4486eca8bb517434d94a510e24b349af94c719124f24a4d54a5a7ce1bb4a618c88a8bb51745c98cc905b221bc28a94aea8bb1b74a5394a4965f2cbc6798d7f27c614546924b2f8e261c2c2738b2f0a2a5174438935f2992052c19882e1179e4f8c5ed54c9899e13341e4843f19b5517634d86b527ce1bb466d85c3023210fc253873527ff4ffc23f4b2f8dc6342452d8a59165e1a6434f8c0f1b264c0c170854b28b92cbe9f08b2ea98f0b64a62c153064e174428654c38b86171416c8153064e1f0428654c184764c0aa5fc22906720cbaa5ec15305b25282a5dc231058209c2a5cc7c50ebe0432a5bc12526b6040c19847f58fea21c2a5ac671103d52ce16c873ea96304642539382a95f342469c8b03279208c41608811053e1e9c0e9873e96f32de45c98b550d360f249f393150a19529664494a5199152b635a869b27ce21dc3d387b91032145468c8119094e1cfc24086cd03c20e0ca55c58b0b02356a33bc67708fd52a634d93e6a94f054c1159325108a1efc21f88150a1a0f2428a8cdaa94b4f8ca4d54a382324e0aa50c845099a173ca09549f8bde09c2a4ec1190d7e4e0aa4dc515192d526616c8320a92f05040915403842207ca597c5151a7116d60408380885b500c21685b528061c5c63b8c730d5e1c8462c842d189e525c9448613186613a41e48b2f184651ac2864b2f9552495c94c8341165d525e2839402a92b1aac237549387620e02a48c46f08da523e3538380a91b112c2375489a62a133aa01d403255231d4627948909da30caa45c23f254d522663a940318e61a6c38d8c770d5e140c9508739029652060cb816ea80710b4a019481290f1134a3c54818e4a313c63a8c59280610b4639948118664f8c62194858d86520a435c73b10d5520e3188714a90313ac1a7835106a60d0c90b91f92312)))) (q (q (ReplayFast.packedGroup 6 0x5a9e098954ead4b026404d85f0ad471224b4d56a1806e06343ba87770eba1d14002810cac2b0834b0a4747806e1d1ab4fc037026a0eac3a3569d86c215cc1c5569b8282542ab4cc44b09455a5e01e80e901115a561fa84010be1559e1df9566acc318d4b3056938d361bbab48c405081617c2b47c289052617c2b46c0ed013602e2b45c083010a15f42dd4753877a1d4ab44c7430f6a0c3a9d0c135021a4e84257568782024e62b42c1ef2d0700a4064568183f2066c0da567f80760e9c9c4567d9bf615cc7034e2788f6389a414c559105220dab3dc09d0fcd38ce71a85211c6559e62f496789bd7033c6f5567984e654ec13856778c763932b3ac1351c9d4a16309867d250959ce1ef80d9016159c60b381691c5159be099810cacdb0efcabf566b8b1a341ab2ac54b0a9a2ff4600859317fd594eb298ebd074a3b329d6d655275a39a2b34c65d0b65599e09c81311c1559968b981f0acc70384b30c0950191597e01f803d04e559769c486cb2cb71ecc1885659811e02b2a9dc54b0aa254eab21d6431811595e29b962aacab08140ff8e56aca70eb41d48eb6a6e3066c9b8558bab161d02b28c0d501ba372ab27c7450e821d3caacc75d2ab159362ef85e7081d592e76685211da558ce31d9632ac93592474581fb1cf9592610481ff1cd558d61da96349d9f3b242908eceac8f382c2908e08ac8b17d4ae156438b1a303ab20c0cd271158fe2c785931ae158f62aa8e489c37012c0238e1aac77036c98d56398a96154410c81ccac6f10fc266486d80ea01fc07680f310d958d62a6854f090a0e62b19c279057158c61dc8380ac5f01ac3ec8378ac5b0ee4b15c0ed087558a69fe82b486e717fc1b983c707d9589e35086faac4b05740ac8032ac47186cb10c6af0dfd533635494cca6134c24257561f8baa1774151561d85f65854b0dc6110ad158661e78414ac2f08440f85615833e0722a97c43f2a5d584e0e682fb0432160aa45c2e72915508e2c494230b0156e62b782190ad1469634e95b89e7b3cf48d2825123cd5846330835cac1f038ca08427f8d2a09fa432c5ef047e0904432560d887e134aad5d5ab10c1582e27386ecac131534362950188965402b03c6b9087e58129fbd3c909da4fdaa1ed43d0dfd5816275944eac071a5426a84d924fa0cdab00d31509a157fe35984eb094e57f6376940f0d9957ee2ba86cd0706129424c55f9872e53fcaf484a30b124e6410995f7805a07b2afac5110e2957ce08c9080abe304fc09155ef8fe221c2af6c879103a18f2af5c07d023d09fe27283d504fd57a61cb86c50931579e35c86feabcb1364991539d8e8a4e72af1c61104e157862cc86ccabbf13ec94455dd910a206436655db81ae0ad4056938f0f39576617282f8abaf1bfc2e5831eabab1b3c40c884eaba7155c1f287e91065574610c81d0ab9f0ef41c055cd8c3617e4ae5c4210c795726114831eab8f162c154863eab8b067c0f655c38c361abc2cc95a70dfd517e34a959d28be0cd2ae0c3d3070156b6ad68886ab7f071c308826caa6354c444255bdab6e1b3aaddc44b098156e62cc8556ab6f20a443155b58c36217437f55b385ca0bd2ad8c27504e206ec11b8032ab5f113427e9494ab5b207431f55aba5161bfaad4c80b0dfd533630894ccab4f202c31e4d79863635e2ad2d3c103c220f43d68306ab4710ec0738418ab4304140818696ab3f08e40f5862f053d5676173823f0669566e086830f2b331ed43b15579873a0d84086957906e9565e3c387d6ab2b00a4018838101721a9cac9c1bd2b2318442b5457b8af6122c1cc558f81aa00d402380f90e8d19261e0843b0ca219242f8558d831a1dd4ac5c75d0221201e034806500c2201c2575589878616e42b785bb0c1216e2ac3c6a90add105e1b083748823104420b50d18096011c86847a38c561c5215cc7430f460ae23c5c78b0efd1d563ec8754ab0b16ecac1c0830981560622e8696aaff03cc21d557d80fa1302abdc6790d0e11baabcc7d90ec955de0a284c0a33317dc8cc557587461d12ab9c5db0bde09b2ab8c31306b955be309956d8d4a1beaab5c21f29f955a622f84670d2d559e29d843a8f171e2c0f15565848a54d60709534aac7022c06055618aca0e02aafc1070d2d557607c810caab7068c0e645638ac607323a9c5650b79019e033806300d206c43c387630ea65566086800b015955460338063001a0044aa855578ebe0442aaac7832aa71d3c0565551815a544c086554f81f60432aa6c1050249550eaa1843aaa971d74086554980ce01a40da9547822255163c38762aa8716a41c041e585fe066c0f25541811a0302a9fc6ff2a7b4a1c18f553b842a07328ccd1990dd9545e9a39516aa731aac17a82f9042e072aa9bc4eb294d1e660208798aa6b025405c553388a61272a98c8190d9d54be35984a708f954b6355935508e119be337831eaa5703440679144aa5303740698f7ea03700dc01d80392035549e1d58eccaa4b3b0473c85731da54a361d8928caa4720644425521833606c2a8fc2630395547634f9344aa371aeca515519a35e4acc293484389fa210aa58c13d0245210e421850729623592a8bc62d0be13e0e0be8f82aa2b08149c455138ea21d82404d389101154463578702aa1f22244174809901212caa86c6030de5542e0808120aa1319b42e484caaa0f) (q (ReplayFast.packedGroup 6 0x4504bf4d0a102f63e72bf3c38308315f963448714a7ab21ec9f247958d8a4f523bfc5470c4207843ca42df8b5253fa16ec2df05ba1c9c3bf81b0afc7054ca7b84ccafc307842bc57df8c461bfabeed28b2c455f6e30d85f728794de63149378aebf18a4baf57d98dc618cc9bc57d78b52198abeac2e12f995f4e7e090c702f6459abe8d78528455f3e0c3816caf9b0d1c9fa57cb8c561602be4c41b08215f1e43486ccae67010401f856e95d31b0c24c4acf959e5ccc57457c581c60282a78d53502d513e62a394f089c313e427057c3ae221a5abe0c63b24b55efe1d68744850701240228282af7b01440298588af231864bc857bb87920faabdcc6a90fdd5ede30c85930d6215dabdac5930d621b3abd9cb3929fe2d02270c3cf0a12138299ac3d507a65c4401981bb05e5212e99a884aaf6313442e8832298d718d463557af847a00cabd6c635081d5eae04280830b795ea63c3872e83570b8c0d557a78c561b042c157a588120a9abd1c6df1022205c9ca87b70b9e0c9abd0c0b502e106ae11981aaaf3f176c2f78272af3b00fc01e826aaf3700bc0b05799821205829b2c6a926c95e5e36293aaaf2b03ac05c4fb7a17a05ec7db5793a2a65d1eba390b4af23164c31f486584760cca13fc86504fe0cd2bc7cdab1b2a163c6d0578d8b323692b81d70306695e2e30e863eaf1305d407593d2af0f0eac3f9c7f300d55e16029839500651fc63f8884aaf0718d414f54178bca17a42f79416af0305040904d918b263642282c5050bde138299dd33b03e15dfe9809399094550762b795b903911ea6af3843f283a220a13ec22b05b20784180827d26221ea2a2dc23328b55df6418881d0ab2093c31f577b8b1618fabbcd5f105e95dde2fe869f0ab1116e22c962509be138422d83d50065116622c83d309b952261e484ed2912519abbac03300a65d2a0d5c1bb03555dce1709406aee317d42cc8831103a46941ee863caedf0f4cb12816eaedb054c27694a6aed71bbcbb4c4c9065d5d9e6c58326aecb183411a826cae931664a98d5312c451e5e0f087972e915d8e10f85bcab5b186c2fa96230b3256b237bc1e10dee5d862c793c0aebf08c430685f0a4f7054c8d787030b961724336927aaebb1bbcbadc29b105d4d5e30683cf26ad4fee1e484ed27f55756aea863eaeb317d42c688292e9316349e056a182625a82a8bc54d2a2d4f5637393d4ae8b1b6cba440a58bd60292af2c5f72e8912ce09a84b2ab3704ccacd55438772550aa38c53128e122061e48880a5371b7c94d558f8256563aac4c21f2b1156161e19584ab4b1af4ad244d589aa57923c9c61d0f25217e106885eaeaf0b64ae4574b8c565d2abaac61b25a55d4e0998110ae430ee4b9057518266553ab4ec3a92d3954860fc9520ae9f04c408644178742105aa04c203036115263589408833b15240ce47498a921d22b6bc2192dad5cb610c972cae270f04b8945638432158ab5dc1452d751d4e10c8752ae9b087cb6a486d8bae21b28d2c5f5234959e62eb96788af70f0c2bd5541819a5502a8fc2152a3d54ae069952aaa53037ca9454cb8bee532aa52c5f72949214635b885090931adc42453258dbe4c92b30c0e12cc1571610695c48f471b043d154538d52514a985c19f26154be601f92f8ae971b04a1157498a8e4a549a140a5821202940b0574782f63ec2ba2d46925a55c461729710ae870b0ca75574189fe589ab9fc5bf0b8a54fa9aec21b26b95cf61c0802b01715cee10a81c8ae730f0432f9737843a16f2b9ac6a70ad95b5e1de96d6ae671b142c34b7983922de40e540c1801e0302b98c5db08295cbe31a8412ae5b15940e647cf8c1a198a1bac03b0f9e1d140048374ae570394a0857298bca17bc20c5551aaa2019ab93d42d0b655c96231816eae4717542f2826cae43010407680892e3f00941c0571d8f421de2b8dc0ed01715c6605280a30be10fc61f885f0ae2f1a9cb7940f381e6087432f82d4ae2b03c421d57138cbe4ad2b88c2e300655c3e2b38380ae1b00c40e5570b8c060f2427683e48fdf1b9c3f7570985c60b949a35707a80e4bbcabec15b02ae1f9a152c0812af90a7615285e505395c1630e8280a66b151c30c9334ac4f183cb1346a5a6061a94b81c5dd0df55c061a99482adf321e4418855c83035be40c056ffa61e4acc29456fd88a6144426e56fb905e4abcb7cc76f11115bde164931eadeb08ac96556f38c1215aaaafd3890ec2553a084c1092abd5bc61f096ef811a033405756ed84c217c2b75c3612d8d5ba61d49388adcf00ec1d29388adcb0ed4044563fac7e35e2b71c04b27391fce3f9842aadc30f0430886510b7909d63da831084d709ac2ee8274adbf012c3a3552d804e008400d802d2a5955861de9560adbb0ddc3e887db07115b6e03587d906ed5576094955cadb30514b4b554b85ca4bda259c4b32a962012b6bc5650b715b560a38316ada707c49868580ada31a9c0e656cf8392586c0e656cd81b20f7c05756cbab42047ab64c6c30a2a520ab63c39f07115b1627e96c3889a138ab60c5db08315afe3ba818cad7b113426f56bb877e14f42605575809655d2b5cc01b00420222b5bc1a305d55ad600c801f01110bbe17782ed0d2d55669c79558ad6704cc9739599ab320442b58c07d010256eab57c36907015ab610f85b8ad574a34b54c62d0b05) (ReplayFast.packedGroup 6 0x22ac546844d09fa1aacad78473094a0eecc348887110a20c440c86cd0da2162c18482f105ea06b4171845b2ede064c0c79577011211dc24281c5041a2b3c2c78ae6aedf113435584fd08e60dc445588ad02de5dbcb12983906fa17142ae8ae6b0d31bfc530c5cb30ed297608c8a8888931ffc16c844914ba29846c092a91aca065c281884111064cb46c598931a160f24407815310a6134c117822d088e1114a7958018a8a17fcc524d75832e13dc22695af30d214bc26e44498ffe1ad416c86df08921c8cc5582cf0c1a62d45be88410462221c442826d106206b4c008d7530822fe2c00ccf70a8a1a74c4693950b16163c21f98011af962d6c5a8448b1571ffc391844905b262ac57758b582a65bd2224c7ff0d6a63143918d4d15de1b9422682cf09fa11242a598b52ebe60e41158b7cb16b17bcadf8bf888931ffcc6287231a9a13f435a8aef0c1a62d44438831059e11343728d7508922df4118826d19ee06b4c46858f316e35f2224c545316617fc67b40178892005ac5ac6e526865f7c6be98b516f9631e34b810905d563163ff86b504521c8c6a698c389fa61dac60c14b032e62fe281816eb17b11cc1dd95c0b1774aa45f658b98c0613b4a5158b78a9a31aac5ac54d301962ce11598a531630f14c1c58a3867261ea3ffc6b505b21b7c3ff98a32c46221c442888310624cb43518507258e589c309885b316262cc56293a787924e9ac59d623315b220c6c598acb1631b7c16c86b53146588c442888710621a8c283885b258e184cb13872131622b9a42dc81910b562c6c5196231106362c3ff82d9315b08a442958598d3a588c4418d8b110e186c2fd9858b1471ad416c86df0d46141c963871f2c4e184c42088851106362cc568cfd158e151434e8229272a2f3c193843d0296628ac56c7ff315a21044418d8b265a62be27494c6b15b4b1c309871f0e421ffc16c8aeb315708a442987b711162102c54d4cd038e162c9dd86ceb14b1b7c311822b103d1ffe3ff86b505b21b7cc529623110e221441888190d46141c96396270c2662a442dc5450d3a216cc4d58a9ac46220c6c58add04520c9c5f2814b314605bc34a835905e96296c5298a78c1e4b1ac52c7ff0d6a0b6436f86a30a0e4b1c38f86131aa62b7c2a2869d045221044428883272a362c21e832702962fa4c51d49508e60eec0b7817303265cf2c50c6df045217ec40f589f883e1094984549987924a5a3ffc71f2e8213fc39086e90d6a1a8c963844d0bb617cc30984e33072052c2e5822b04522104443888511062224418881d1032362c39d94990ffe626c5738ac5084218f432085a5067e2a3c3e395af0f42129415a818b0a511ffe35a844d307208a457a869d15260cfcad787c508e612943c183710d9a15742d087feb13b0d4c0b75859b0b25d5ac4dd1a52bc20dc4252846aabc31a74af058998842148ac4bc3bb08e54dfe9bb937eb12b022418b80b7038e09aac49c229256e0c9ac48c2291501623e08c8d1cb11b1a742ff8558b11708c41365889829613f42715887894e148a93dc3af0e89203e93d880eb107140cc41527b8f6e222c93d5885846218a4161829eb107112c25b9494b1031edc44587bf102a10fc37f85c909a560fe3db888b0f7610fcc1f9394b0ff18a4150587d8bde0a82c3dc6b50d36617ac3cc19b0f1606d2c3bc44d079e60e29b3d3670da161d62109644946f00e4495855d299a28dac30c3970945617e16c973f0dde617cc30587384620a82c38c4070be161be362862f0b0561b603f807d062d61ae3128584871f16ac3628625071e1602b7ac6232de961a62ed85ef2cbe178c1609573279e06ecbb758678b16164ca7f8d5eabc708d4af144e182be1382c32c6890b01618e2c98848b0c35cfca1e585f90e2172c966832e8f27164c0f08792afdf08941558258a8af1534a2b54a185b20c9aa26c6c52fdd171e16c86dd02a65282081c10302490c7e2e3831e90b30ce4a5f85c789921bd22e0c8590b82171ca26585d8bc60a82c2dc54b0c2231aac2cc5992ef9615ebc28588b0ab13fca1b47058c661c12c29c5f70dd94cae2a386212655614695e83130395613e03e82d48feb15143fa9466b09b0e441b7584b8d8a5f42c24c2c13081515e2299456b0730b64271814b30721c0a422c87710e24e549af8844b08f164c9c8d32527224f02af2c61b2bc96116229850f288a4a92c21d2db053d610611895beb07f171c37f583d85fe1b4ac1dc60319c560e69438326a88b1b141cb95e92d0e128a968c1e12f6d17362e885cd25a2214a42cc6d910b24e544418877288960de16c81532f4560d62c98574b06720fc258c4b12bcd60c630085d2b05f0aac745553f8c4608aca9f582d855656b2c15d5f50bc65bf2c14c2c90539609e2f28270b04b18242b448518b1e2142c11c60d04e1608627392aab03f187c2bc53bf867208a430293beb03b16646b7581b8a261e8ac0cc5f5103d605e07d959ab02b05bc0ba809702c1604e10782d4a94b529437658118c5617c2c07c15f280d60361188c6ab017068c34b580981ce5042c03c5ef07a60f54b2f8032b00b13fcab758038d861a5ac00d4ff1a515ffe114976aaffb17bc27157fb82be4a92bfcc03f05f15fde27f92aaafeb18ccafa57f38a26520aafac6c32be95fc61cb86c50c5a508abf7c39728455fb630f9744afd7))) (q (ReplayFast.packedGroup 6 0x189ca6145c9922e1aac116869b03c61ad416c831d146e180c27793e70b8221e4438843d0e7a4a2c96684730dfe0dc42e585c907da0c9c0548cd9829605ca51bc6ab0d6a3394372844d2b5e11cc25283bb2b8260e42e5822b0dfe221440c86d106120bd43498cfd2ebe2d4248bc22d0d36078c35a891689cb0f3c2724917922e15142fe89c90b9e28da530c4fd2d7928de51b84fd178d28de5e78bc711fe240c2268a3716265f7cc598886946f113430682cf0462624a4e4c4eb2945245e5e588c38c06173e27794a2863b054ca9b422d8d6a078c34d95e5089213bc27584e70bee0c742e7814b045a1aac672844d2b5e62f427145cf8d56588c4418d8b110a2064443881d0c361ad416c86df2dea0c9c11185cf10364e5421e949508e612941dd86cd0da2162c2c9830905ea1a245a8838119f60d9ca1d431d8d6a078c34d95e50892588c4418d8b09de13ac273987b11860c74c3b8bc691870b64b7a83271796088c2a58611178e2c4c278c6e518d51126b1188851032591428d95e083c71ffc37e84490c6e078c39244af85e20c2436a422da99a071c2c582f1061254c20f1c1e302a6078c22496231106362c99682d9064e1744461891709e20b6422496231106362c1938229045a08bc2e785c50642078c35a88850f4e22bc3ff86df272a111c222843f2c46221c418833f0f8a4e4c39584af0076162c51b491783c61b7c16c84492c4622144418d8b064e173c35a869b272a10fc222844731721714278822d045e088c443881d1062186c530803b234a245c40d88fc922f245cc4189c894c30b6435a9623110a1e9c4578887103a186c5308729100a12bc2c585931aea2f2cc418cd89aeb206c5e694ff178913c616c84492c46220c6c583270452173c0f188850d6a1b7c278869b31724e5421f8a8731062afa257d623110a2064443881d0c361ad431e86cd2a620eac18684ae89e30b64b1188831b160c9c2e8932d09e2230e33484d289e30b64b1188831b160c9c11487ff045a08bc2e783210d6a221436f9395088e111446184f0918f00e4bd49680915f0124023830689e3231ca7941e3832e140c95b84f10892065c6ba81e30bee588c441869b1b16221435a82d90dbe5bd419382230b9e4e5421e861b2c46221c40e881b0d4e1844b9985032552243c58b82c104da09c40e180b710b71a9c239846f06fe4cca278c1970a064adc22481971aea078cb1188830d36140c6c5888510321ad416c86df064e173c9ca843d09e21aaca4a81752f46129425e84bf007a02dc01286d101120c240e082f089e31a6caf29623110e186c42d84f12ee2240242dd2a917c9078ec51869b0a06078c95b86a70a06588c4418d8b110a206435a82d90dbe0c9c2e79395087a216ca4a816f02ea11cc252803d012e0df436880b9061201b4b8882f490b74aa454541e3ac46628c34d8503110a1e9c44388310d6a0b6436f93350d56620c42d8ad102de22bc459873f0296588c4418d8b110a206435a82d90dbe5bd419385cf045e08b49ca843d292a129422184410da21b34397830b0b261e340f15335951e22642784d758a06065c95b8449266a35d43ff96231106362c443881d0c360b6419382230b8a206cc5d4d758a06065c95b93350a06588c4438831110a1ffc35a82d90dbe5bd4c5d86ab10b6355c6ba8b86a66b140c0cb87ff256e588c4418d8b05b20c9c11492a915c5206ea6695c72b7d13c634d95e52c46221440c88871062186c35a95ad2e9259148d295e12ee2037c186830b2cfe206c2784a61ac46221440c888710621ad416c86df0a8a1a74ad697492c8a4694af0939501be0c3418583a7087e4c22224c6b508921a6c53094fb266a3524c5c8cf2a66b112453094fb17ea1aacc518aeb141a283c34d86b5089a13f4ad78473094a20bc1b88887110a20c440c86d10d9a0c242c595b305e24cd4a6681ad307250946b854fb94c2112434d86b505b21b7c0cb8503307660fcc5c8bcf310605bc66d814b29f560fe28181970dfa0c64c1f86ab02de052cb7a984104620b04adf8d75302a00bc22897a2b083140c0cb8175016e00f45b688e92b5e12f425f834926ee55c4044583fa5522fa2c1dc44914c2140c0cb98a30d361ad416c86df1526620c56a816f02964aa4a7d8adeaf4711bc23984bd07012986224869b0d6a0c6453084c331721c8cbd182cf0c1a5e74c1d82311792269413682712b7e07040dd80b7016a4d54c5b815309ce529ac1dc44914c21c8c35a869b3172054cb7a8b4eaf47112453087230d6a1a6cc5c98a3158553ee21f983f2f462b3ea7d84d294c3112434d86b506321c8c56782cf0c1a5e745308be313be60ecc5a8231308209b413881c1037602dc05a9355316e631627394a2b16f1aaca4a8473077602241c0818f005e6052c5ad83b0d56277c167979d16d25f7cb7a960b1106052c0c9818f255a1bb42738173016a62ac0e081bb01124d54c4b9494b1570d64178560bafbe5bd4441814b255a582c0b74a618e462b3c167979d0c1a113427e8a610c5208c49e7989384e202d4c34c6e5079e31ac27181590fcd298622484fd089a1a6c37e86b506320d24c3486ab2b5e11cc25283710776298437f8887110a20c440c86d10d9a0c242c582f106ba53340d681c10326063c50285fd0ab961a658c976f845661da567c44931461a6c35a8adb115a) (q (ReplayFast.packedGroup 6 0x8a4193814b0c6a181c13b86b5110a1e9c45788890e764cb444383d90f1e112407781e30ffe1aa431b82c90c120b7c1b293eb13f627d45f68d5f029e053430f9745078e04742c585771092077c0ec872b0e52231c3cf87dd07125b1c03184ad057a148c1ed8258823b1a9c30497330a9615ac2b48663038a06fc1bf837d087202240c783150976052408e816b05ea00cc34796a486cb181c11482d910a60d92396c67127d50d9616c8229064e03fc353975713ea357c30f974506ca024c3bd877d0eb61cb408781991abe4cec0ef9021049e1d22354c8831b16221c40e8853098f359430d842130ce18f2180c30101de1ffc0f1844915c6220c6c5932d315e2b2a224c6b5089208a4c6144af884217e4320444981de1ffc18084490d6a35d454044499082112434e8553060203bc3ff84af0452230c54b444988920c0407787ff0d52131c25746a98d6a078c443881d060203bc3ff98c30b8a172c1148b052b962b2a2e7c61b0c7911262c5830101de1ffc35a84490b9e139c16486291106362c16c844d098e0c9cc1c814b0bb617bc331968d02e20d4c1fa82a2898f1b9426345cf88920b24314858b11121cec4418d8b0602078c16c85cf064e052c27e844d09c6176c331841b2d1a5f3c29345cf8dca0c0407787ff098f088c1148af90a96182463544498ffe078c077830104ee1124257c6b531851126443881d0e7a17142e585d1045e08a45828af91596169421086412bb60fac1f484e706e21a9c9d94301848a03bc0f187ff0d6a0b6418086e5098e1a6434e84af1476300c51c95af09fa1134252847307765704420983909c6221c44185c50b9608ac0a5815d02b220746c58b8706421f9c224975f067e36543e384210c825bfc3d0863d0412062c15a44af8d6a1ffc07783010b9e210444288190d5253340e395af0b16129425746a989fa3402263c3010d52210448b86b509fa113499987ff01de210444384c72b5e1aac4618473170e0eec11596af30714cce2e898b09aeb08acc61491786021aa4442881901de1ffc35a84fd089a245c680d76f16411aa611883010dca616c35448c38d6a0b6436f84fd089a56bc355847307765abcc1c85c528751aa618086a906021b940f185190ffe1bf427e844d2b5e1aac23983bb2d5e4bc4baf87248d530b0411886e501de078c3ff8c0317a661d4608860d04da06b44208c6b110e15344188c0b0b1e6232180c0ef03c61ffc18086990cd21a7435489f713f6355c5f6874ba99a071ca2982f1077a230a354c84111064cb46c593eb08921aa430897330e9653340e39453077a26ec17888c386260c549bb98948e970b64a778b208d530b64a778b86889308c41608d012b7e2f4a180c0ef0ffe1ad41808841110a206422498a917d9112642088831b164cb422494c68603112412280ef0ffe1ad416c86df0d5227d44fc8d5719d615142ff830110822dc444388852a7e5bd4c5287a7272a03fc1e383cb067e1f143a5872b03b61cfa180c841058203bc3ff844903c61aa46ab8ceb0d6a0b644438885111220c43d388190e762fb4461830306021b3c2a4988f03a6162cc378d5e91870c2417881ad311a162c365858f0b32148c6af8d65083618bc3e746a99082220c9968d8b298d131e6018b2130022f4a224c0ef0ffe1ad427384490d4e131c420888510322fb40e389170d2a0be2263c0ef03c61ffc16c84e91082220c6c584c729de2d62263d84917a511263ff84e701de1ad416c86df0892355c67585ff10820c745f644498ffe078c27380ef0d6a0b6436f831909d2210468089b9137622142a28449272a342c26382cf0c1a5bd45ac8d7517a503be07784fd266908b631297d681df1a6c35a9335045a4ccc35a81e30d36628c077933511861aa427788a3113e1134ad78473094a0df4420888510321b4418482f105ea06fcb88962507aa138a999c0ef31464ccc99a869b0d6a5104116c3cf0459510616c86b503c61a6cc5180ef11861b7c2778ac528770c7442048c391862a1a99ac6b50d36628c07781e30b82528c2e285bf0c064b2c0a98ac0a667180c2fe8ac48b9300acbcd45c189d613bc560422d85b208b218ec6ab0a8a221c442883110324e5421e949508e612941b89334845b170421e98390b8a528a077c69b0d6a172407784e7063a62a495b80ef09fa08b218ec863288e2182116c6b503c60c745e340ef8d36078c35a88c301de172411681e30a321ad42269333299a071ca299495077a0bc418a9425a5561302999c44d0d4e18445e78903059e173c589822b2dea60e40a585ef2ae609c40e1847302de0dfc0c796968b9f1844372854b301903be2e4987b0d361ad416c80ef0b8a16fc37586ff0b82221421e8819122e173c5e34917a99a5104a4a45cf82a64b2a077c5c90c221a9cb99869b03c61ad44e485cf178e53340e39453077a0bc4b0589a301de0c4c18a98948b9f2f1cc248b4c8b931a6c0f186b50b9217f42e786b50d3617242fe98c5122e1aac35a81e30d3617242fe89c90a8a08b4999844d2b5e11cc25283711082221c44293939062206499ac55d0da206b49dd533385b21b7c18c89a11346339c167860d1aea2d34bef960b110a064c9ca843d316e0704c554d75846209c413680b7016a07040dd9355316d172634d86b50b92139c27e8d7519ca4ade30194a29aeb1ad418e81e2946f) (ReplayFast.packedGroup 6 0x61296fc6b325bd18963129422ae871834ba155fb8d6257ea6cac58f0b3236bc6d486251b29610633f86790a2a3302637cc6f07d560fe19c943cb077329c00b8c52b0736294443581fa5164d32c06c4e728cd31be00b8c6ea8874d7ca21580198ea005c66557fdaee21ea2bebc391081d5f3e0af97fd29a55ea609b818d270e0c3abb5c839105d548e35796232a465782b82c84129ea2cc2afcc33930bd19be8d787030b9619ba90ed21d234157be15784250c81570e30d91aea8f308941559704a53708a419c976a8cef1b7c16c81190d7e19da6bac1190ed5139628984e4998f4d7c966929a998b0edc661c2190b79330631695f8996f198c656c5db081d328635885f70b2657f264ac5f72f6e57bc3764c8781c603225ddc19706b92d062c9858d1b312adeb1184212591260e318840e93030ed41cc43eb87d6328427e8981190e1a8c66297a9195a330c1f58ca1089a13bc6108cc728f20fac2898ca093030fac65084fd089a26044c195c3156e2b3c6628bbb046617bc118845b09c62d04b128c8708e65ea465684ef07d632841be8cb728ce21c4945851329ea331a5ddcc87192a3304ae18ab7159e3314bd48cad07d6328427e842109de2eec65b97cf28cd2eee4c089831aea2eeaae1cc9519820fac65097a9195a17ec64384212fae3314ba08cb70e2e330cae18cc6afaf325466097a9195a321c21083eb194213f427797cf2952330abe7c87b0e76113423784a50a454ade1679822992b1c7c66297a9195a321c277871f198a330c38c8cc7190e308634d86af256d0fae64383eb198e3254610541fa7f2081c10486ce992b0fac6638cc30d5e5ea46568c87079213a438f8cc10c36507c3d4844b19293086662883918414f7e30184e90cda19949ef93eaaa0f13a441c95070e06205433693eaac17208c410932d25164fac336870287d7330c64383c92f5232b4274960b27da133c64a814b0d861c5c38c8cc51982180ca54842110f21cf428a83eb2e0202a40b5560b902a21eca54960a90e721cc2935799ae325e62be5d5132ab9508641387392a6e46bc40a86650b7e5082610c82f18415f260809814af730404bd7c09d02c15ea6390871b0e4633146638cc31982588c9548ca11072321abcdc52307065f22bb7c6b9261d5bfe353856aad7b13aca33541f8bf21a8c21084e90dfe221c444873d0e760f942918371094a507ab4bc38d0821582e38b8cc4ab9719a437655c78a0e05c2adbc517081d557e10781a5050e07b29b8d5232bcd07e60fc9370aa7f0eec020804d01ca4d72a7dc2e9066d53ce09a955ea8271b749f6843f2825538e35582f8a9870364b4f54598d564ac2123c23b048d4f5640a93d4a8af1b1c3f754478b164e8ebbb93a328cd5106236844f070150ee07c8746a7df08c416195bea6f30f2440f533f83f261e299dc6e726f14cd62859458845b182411653338dca515a980c54b2f71459635b981ea0430f0ca02474989fe057c19a86810e92215a461c313118536562c5858f0b0236a26bac61128a6071c139936506fa02d4b884d018582622a635c07f0b792e1e1e484e907d506be2c781af0a912b3e2838a818c264a2251dc1310e8d27d62c78d96922f177415348c78d825f2a461c21905e122be0a5816a90b3181442c48498e7662623ffc51328f11f760d281f48efb0e4ca11477b8b26163c5ff4735a65a1cd2307c60f2e651d262ed86fa8e534c945cb46a9837a55ca263d2cd264911264118522878f186431e4389a2ca05ec7df4373a8ce57bcbb043658bb615ba1b1c3452d9107a60f48284863b1b8c361869709464c040a096ca86030dc42c593ee83c70b649db41df8d8a61820d7d5b7311906769d186ec829f0b0c3e7414d8b165dda08ec23303d903fe1b3838081df362c9968ace81271a9cb0d4017908206bc16c88831b160c0411483270dbe22140a7869d0d6a15149ca80ff0c02616408e87a7115e221c22480ef03c614643ff86fd06322dc46758d65314a024c1e3819d13ea11dc0a68016829f0b644418d8b060208a4429814e83b3189c20941af85b262b4180414f823a112407781e30a321ffc37e83191aae053c0cecd1d094e04641a4851729c5053e18084490ffe03bc6758607023a2dc431182d91106362c1148327110a1e9c443881d2622078c35a84c705be357c0f0828502fa0c1a08ec2d90602220c6c5822910a60b644418d8b060208a419386df110a04742a286b50d3a4e5407f860130b209dcbab87a7115e222439d8819110e112407781e30a321ffc37e89f517da33ac6b2831d0592139c0ce814f1a3a129c36686d10a4616842cf830d0846145c3a393f92065053e4fa86df05b222142a286b50d3a4e5407f822908ee05340a78016833b180439e883106c60dcc12b855c829b221c4188883035e0674c4681d303be162cbcb8d5e823b0b644418d8b060208a422480ef0ffe04744298cea823b0b644418d8b060208a4193814b11121cec996888510321ee422480ef03c61ffc35a811d08ee129c9f689f713f62fb46ab814d1aca0764334988f08fd0766304854b0d561b4436683090b1656cc17882f50ad206fc347837d2f5e28da0a6c4212dfe148c0c3933e823b0c0416c88831b1608a422480ef0ffe04744298d1c823b0b644418d8b060208a422480ef0ffe04744298d56823b0b644418d8b0602))))) (q (q (q (ReplayFast.packedGroup 6 0x285e27e87fe942b1aac37285e707aa5f0a197c0ab1a962fdcc02832f15d91fe6055844d1a950d2e302929a81570d2c6c28a151b0e02ac65886df0e3e33d46bf83c90c362b3c2838aed2c4e08a46b98a13110e1fe250ac34b0e2e3612509c5453031284643886f287df033c9ce434b869620540558cb102a633d41e483ee911721c437643ef89da133a1f3c3ef0b860f9a419c54d0a9616e23cac60309da5eea380d38703190cbe19787b71116603c38b8d86865f316c0558cb104520b64193814b09fe55b42ed96c285f30be43018cf485f302ac658832f06722fdc576879505f1169ec0f887085f30cbc0558cb117ee35cc34f8d8705f235fc62d86bb06722bb43558cf53172352c372844d2b5e13f423983bb25e25abcbaf98892dea2dea197cd87015632c42d385cb18b60cbc3db887d11164a722d3c2f91afe361c0558cb10a22169c438928b3131169e0558cb104522bb411585a716f5144638085110cd654f2288c6ff0cca1c0217ccd8718b6186c2fb80ab19621b7c16c86bb0dfe221c44288831062362c9568bf70d5652fc57685111a961e546b985450d3e519c9ca84e7087a62cc5bd95af058211cc1b883bb0aba155c1c081ad0b1616341b382f92e4661946bd4795942e284c3a54511815632c430d86bb0dfe220c6c594bf15da4ab45fb8a17142620cc67a434b91120d2c6bf8c5b0a225d546c345118a22352c67a8a111b0a02ac658879506722bb45fb887b142e284c419c4ed28ce1d2c6b9451190662fdc50b8a1309fa1aacad7844d05f20bc423982e3062a0eec22d8511098120ce0558cb1142236143ca8bf70d560ce4576834b1afe17dc43d8833035a071c6b9869f28ce1574273837119ea13b49d98d4a8f2b28545bd879515da28446c2887b277a35ccc248bf6942b1efc0558cb103c6316a3cac7bf0f2a02acae48cb094231c5cc4a8d868ff34c3c35d8c5a8f2b02ac65882d918b51cde2fb86ee8e5f1aecaeb45a797ee4fbc9de8d728b0b19ac19244d58a8a1b7c11498308697222438c8d8706962dec9a68c5a86971c7c6c287191b0e22240558cb106962bb4306823118b61aec9a18d7b0a9a13c467a976d1a950d2e38f8d850f7e02ac65883392eae316a0edc2310e6d02ae05581db1b0e0d0cc54833083b70d2c57680ab26f62dec1128c5b142e284c37e862303b635ec0f08bf70d560b8419a85e50bd217bcc4c888726220f64142883522ca02ec6bf838308321c7c6c28cf51072352c95284d528ad0a0610f831683b702ac62d86bb26f62dec31186db06962bb4112959d142e284c0ed8d730a8a1804c4c8887110a20c440f87a7078a2fdc35582e10f2a0cd469385e505021cbca1185850d0e169a397c6ab2b8a07b410882f28b4f02ac62d811905c20cd412086ab06962bb46b986012b3a285c509858b08820bcc18483030cd6155c1b8836f276e00ca220c21903950a060558c5b17ee0b845098a170d561e54693811926f62dec3119899110a1ee43d386bb0706120c33a830306124ac20edc5530ae202ac62d86bb26f62dec311834b15da0894ace8a17142628545089899110e2214988881d0f722fdc35582e10f2a0cd469397790bca090408c93ab1afe17ec15588350c8218fc14081d303b607541d6858b0b4e02fc2c283930ff20e0c019848301ee110439753ab81560b8419a82410bca17745098a170d5656749bd85a90ad615a4ae293ab0b0a1a1c1b3810b006562ae173823f066d62669698c5a815702ac0af8d4ab0ef0944842586f9f6a455c0bd90b8849b1824a45933b27ea0da4340941c815733d4c378d870e2e36141a1834b09da055c0ad80ab30ee058c0b380b92a6a459c03e8fc102f6047c86340abb0de361c1a1948b1426285c0ab815b069602ac5fb82e1315502ae1a58aed015661bc6c383430e2e3614a458a13142e056c1e486dd02ca4d54c4c824d0d562fdac4cd157207e61e6098958c849b0d2c5768605049a094c5fb82e12faa4b845bd8c5b0efe35eac3bc3432916285c509935517ee1aac17097d525c22dec0fa8c5b1af60784794586f829661bc2738bf705c251445bd8c5b0c464b4c441932d30ed61bec3c834b15da36143028a13142e055c0ad86dd31320ca45fb86ab0682316c5bd86bb044a188c381888705f262ac0df8d730a8a61bc40f58ab8d5600cc9aa98a32a716266c4c98a985c22fdac4cca171426055c0ad948b006662649aa98a58d4e628e1be8472b133522c1a5953917ed61e60a5987917ee61ee1a79458b0f361ecc3c8815312b2224c07587b8d4a2fdac07c82f18b54dfe1be941c86970d2c5fb47378c661cda1a5ccf505c20d2cc078d4a869761ec6bf977302961aac1e4834b0bae184c3088d851ae613b434f946710e24d7c268843d087e1fbc69386c318b657946c3434b942e284c1a5977302b6055c17086ab046a516417c81bb038200cc9aa8473292a0dec0a3937f01110d2ea319773046a51640b3834b04e1624e04b8032b11751ac267587b942e183450997730d5608d4373815b02ae1f9c51b81bb257954762fe951cb0f3139cc3bc4cf30df0f2467a58518d5600fc17b53b78d566144ad944c989924edac33c75f0e560164086586186865b223c1c201056a1e7c3c18745000e06c20fcc04903f1617e2c792dea9a3054ca6886750999616e21f815309a5616626988170ee2) (ReplayFast.packedGroup 6 0x4b6c0fb82131bca3a041798ea701a224cc60293ab0b224fe26c8c04f00a236425c8cb9112722e4452a85df0d2217a4349854b0bae15342a8854f0cfa27d46d1965f2cf22c8ca2882c104da4b6cb1c81cd0542021c041809500662f0c1c08da71cad39ae0a98bee9caf152c34886930a9a042c09192a517de054c9418e389b4f059c2394da38bd21a4cb7294512afa0cd25cdc805173527d6402854b0a9a1544942871f039e16cc4fa8b9b9d660d44ae44b91900a4eda580d4470cc529565c8854d0aa209dc0fa854b1602295431081e11ce20d441a98e3d1b4632fc6698b9b0d3e06b4bac8ccd0e46334465a83730a3a15da6d1ce6b1b4639bc40286930a96154433e82f5039e2a641278e569b4717a42eb82452cbe201433e92b12d8129565c8854d14ae2954a5e83ea9b23385c17f8e6e960315342a8827703ea152c942871f13ea16cc73e8eb303c20d44580982f1b452e26402854d17112e6e40285e90d26175c33e8e6f04da0bccb724b9184ee2014349854d0cfa2e440f082f518192e4618c854d0aa207d41a48e7097134edc60648058a961534baa834f173639c44028315250520161a78e9d173627d41a7854d0bbe0d5c2f49755053e1a4c9538805171207846c897452cf6175c331871f1b520ce45808c0d265210ccad94b899736152c2a68c6918e2163c63d48059736177c1ab85e92eaa0d3c14f854b0a9a2e445c4858f100936461f581e116912e6e1a7967b1d6520166d38c7b03c22e6a25ad525096a20143ae810d2cfa383a4facd910a96153422989f51b45549ea9383af075a3b1aa93d5271da55dfe2a5854f2c615be62fe869f2df2519abaac54d0aa2585aba2c96314ae0784479545da8ba3952a5ec5e90d2652f29c6c5df0bce4e32b3dc54d043e152c2dc967b010a0f0c18b869129595cc61e19707843a20cab82ce41049e3912b72cc192dca2a62994c5e90bae4ca2b72c339178559ee2a5854d043e59eab60c5df0bce1a4c2eb8bc312725c1c54c4ea19b863a7c1ef8ea0acf70ef42dc56778e9a3622abec8f111e655f2b1ed3af119157d66dc8e4104a238ea708c271039537667088dd902f638a2ae4c5d70bd209b4ae48e8aabaf080c1038e58ab9319f434982f31cd23a9c1278a98ab6700fc2f485d704e207040768088aa7b15342a7848d0731535e30184ef0de552fe2528470a97b55f419a545dac7a38eaa2bc4e91ad9511634998510bd2152c2eb85510cfa0bccad984410fce02d413854238bae4b1aa0ad599061d4eae2a5854d27554ede349867d05e91d369db84eb0e994ede6a784ef19d94eae602858d181906760ce8556a70f036cbd4536982724e726c8c54d1b2216642c68da69b23152c2a68d911b354a7672a96771c814a6e1dd846e9cc7398c76285551d694a56080967a8aef1ac434e858f282a15da941cc17180a163c6065165877e4da26d6c5d52e6136ae41393429b3f10fca364d938c061a6c2c995ed27c9316e33c867f18b535d62ea96c099431a6c6504d638b1660925fbc3cf17ed11262758d09089134e69a183ea9a134cb495693eb0cd2352a664c6b1250532c631586c12f7931ce8c6857322f5316e02780530945303e344977e97275a3c05043f98e064a1c95c43f187f20fc2576c0532dc9296e0718a59b0da0d72229c45319922bb46b18a5b14b2210ca1b4b7b840e58ea581c4fd2555114e5bd8dab08a6220c6c58aed1ac613ec22695df0bb6184c2718b03029608a419382d918e52dee62d8a5b14b2114c44192ad16f60ce46078b030e96364c34f93e71a112dee62d8b7b09de3422229c453253a36b2229c45302964a6a3b5c51314c1114e5768d630a26114a2bcc2d91ae9114e94d9295172618c43b58c7315da358c1e7822b264a1ef498883d908a6367ca5e857888a7114ca2245798c420784142857901765f9a3b5cd3925361dac8b28c728ed734e494a8b93253608ac1a88c7326b60b64a6b811919621dac13c90aaa5374a6c9c3529595da358c94a8513270f2bb45308d62a5372bb42898d62a52b18cc5768d630a2631cc1a295f51a72459608c91649b0f04fca854aed9b0e141c6c38aed159e2c0a576d29b1b5a2bb46649295253b2104639529595da332462d8883265a4e9c6844aeda53636b46c396271b26180494e8b930c4608946c396271b26151494d8dad0dba34241e4929515d94a76a6e8c0ea5371c5c6c3cc0f18b636ac28c8a5b14b2361c94d8cc9253a0b841a1833102ae056ca458033260617a42ee86ab28b254e4a3092bd06260df43f792e116f252b43619584a53b36b457688391a114a6e6d58d871606316c437c4eb10dd361e6c3814b2ee6054c6644d879b56342452d8a590e9652246c94c5b98b631ca1a6d45929560d340b74c5b8156316c6c38d388eb31c8405540c180d61d143f0875901820e2a62dd29b0d761c0c441932d01564aa46b1872118b636aa94dc0ab0e3636b28b2d35b2191361ec418c0e9b0b0ce41148d7f8c4614426bdc61f0452181cba24d7384360b526a5c4ed27c92dee5bd86f29a4f0324a08945c99eb05e47e14cb1823209dc11582d9060e1e943d38d8b110a214cb828d63065e36b262dd3c91a112fde318841896f7180c6844aed905e31ca2e5c43f310203bc19388830b961bfa3fcc6132bbd0cbe27e82f9889a1ffa055c32f1b0a0be40558d4b0ff2)) (q (ReplayFast.packedGroup 6 0x38760fb854d0aa23a6c0fe81f11cf9386670c8a8f01aa0034bbf95271c3a5a847074e1d801a5dfc70e8e19151e035401a8e312a4e3a34b718e929c3b386475e8e1d1d22382a70ece19151e38c40068ebd2efe549c7468e1d1d231b2c73ac5030155387670e8ec09c332a3c718800d2efe549c2a68ecf2c96591c70c8e9704163874760928d092a563c7104e1d84162a3c06a80350096562a70cca8f001a5dfcb2596471d9e035401a8e312a4e01042908e950416386473a8ebf00961d043ae85df0bce557470e804f252a104a73aca8f001a153494684952b1e387270cca8f001a5dfc76780d5015238cc73a8ebf0812386273ac0fb2dbd393e0c6971d0569392e02580491ce938c609c81371d2d37ae06e8dea9c4f3b4c7138ec4951f00345478e309c8f081cacd4e29812a02740b94e018b1e34ba547ce01001a5dfc2738e290bbe152c2eb855102d24bc4043835b06b24edc33181cd2846301c7458dd51d4e39a41298a8e980f1534b2a8eb9100a16646034e299c920032700c00d1d22376c2a5854f2b9e3802547c5e90d26152c2eb867d035a0bdc1378a97033a2a3a700d77f1caa39341d68df71c9636e406c8e9f1c0204cc09a8e432a7e393a700ce011c76395c71e80491caa081401c87410eba391caa78e289c8f03947388e469d3f39347258db901b237dc72a83ad1c0238ec1028039009a01042ef85e90bae4a7433195f504de22fc74f92951ce6384a74fc8bf1b7237dc71496590e9e05b43a284632ce9392e6fb854b0a9e392c09a91b31c9d392e026854f0aa2010404a803301ee37dc7268e551c0238ec1028e4b01be390472b8e3d033604343b087852aca06c2725ce551c0238ec1028e4d075a392c026854f0aa2010404a803301ee1d1c6fb4e4b8a96153c0258e9e9c0338c472a8e011c865dfc2318e4f0d962e6c2ef85d7253a198c2294e019caa5dfc72683ad0a9615442a78217039637dc01b8ebb1c9e04d47188e012a3e0e0472083b12ce2037c1048e4b009653ca700c037048a0eb42f485d71b7209c406c95591c2e380471e51b387760e0275ec6910cfa11ba75dc4631c613ae62a696432ca93ade300833925893ad607c8ea985fe566a74fd4931c953a46006854b0a9e58c400680bb0bbe179c2098e8d8a96153ca494e83827a4cf2739c129287539ae2ef85e7082539862a5854d0cbe4e5a724c54b0a9e573a37ac3390de938c6348854b0a9e19f494d83809c335dfc02085df0bce1a44349854d00a64a348d98415092a042a0cec69f0bfa0672702c13d2a15379e02781011d71371e2f385df08292b2e1da953c801b00347024ac3959617045614a55809a538244cc6612afd21b61df84c08023196c2d9400d801a4a0c748820704063a0c5cd8e60801b003475b92831d2204cc0088e1901f204343b0886d0f0a39aa436c0f9008e3adc9418e91026600dc2a6854f0eb61d840a193890736594c1cf8eb5073211dc08d82ff14aa39ca008c00d1d6e4a0c7488133006e013c43688990ec239247468de7008a1d043c08ea91cc25d440868e3101ee00440d88eb91b8e095c74f4eb98aa2153c01e98929d53003475b8e4910da4a0c7468de70d2619f417a928317363a0c0228e91026600dc2a5855105f658e40e78e731d7a0914b194e8d91321d8402792831d2204ccba8810d1c6203dc94a8077023d392606f80dd1d060d6c7244899801a3adc3c288991cd7037c0698e6b1d06379c7398e57841e38061469338913300dc0068eb710da4a0c7488133271201146f3804b1d6a102475d486d87360eac1cf8e011d7100360068e3110da39240bc8e8c90db0d4c7544067811e035c056400d801a395c724400d801a033c746400da5063a44006854b0a9a07dc10582071d7a3a0c32f83c10b6d003675492a50e9e1e7c436835125061a4c33e82f71cc23a4409986911d064ac40068da71b8d003601b8251015a556444c800d00ce1d02958c5e90bae09b2436d2830a9615445cd8e832562073c17d824510da39cc15a827704f250446f352b1a5064eda952d2831d2204ccaab5283869e3aa2746cebb07fe379a72bc6910cfa395a738c291282139be0b484729cd73adc2a5855101be034c06c8e831bce371ca8f95351cc20914a904e5782ca11ca716c3b7081d385e02481ff0e813806a9e8eb497371a4c33e82f52a752e461cd97072ca527d606780db1bc120162c7858d08a516465c8817702f2375a179c54b0b22153463d89f52cd22e6c40286930cfa0bca5cdc963100a5114b1c49f58a9a164463886b10a9631a42c789f518fa1a7c4028eb31d360d441a98b9b1d1639540d6820701b65ddc9d1883110d21b3428e97a893eb20144fa42f385e62eba6f2c54d0aa2083c0f84da3b0a224d26c8c11100960e8ca2a4b919c2605f46ed4b89811e576a52ac54d0aa2084c0f8459194aa20145c48b911d3a16444fad3b713e916462c88805276e3a346c889352979164640286930cfa0bd46d18e1717860d44740859101b6391409e94b1023e040471692a51cd516464028e8d1b46385c1a88e81040e30642a58c050bfa1a7c5e185910f3e5ffc15a4591900a3a341a88e81040e380409989371266152c3af85910e8a3a9c1cd8833021a020c07b811e8b2324cc60285910e89368e4028e8d0d26152c2a685510cfa011c17f812d1cde07c40fa829925b2) (q (ReplayFast.packedGroup 6 0x39416a48bf945a37246de8f0d04de22fc4d883df219a159c8438257217928b66e48dbd1e1a012484d90d125f2370484390e51b4e28b44d885551b6e03fc8664dc99b7a3c3413780492136434430686111b8243946e483b31b6e43646d389b09b9309bc30880451ede434407f90cd052a4344024909b04de18343088dc121ca36f47868da707be26c26e0c213076e15f42db4dbd808a3dbc2bf96629b6f0ecc1d890d907be43326dad0cd1b670ec407f457f8092426c0228f6f0532432214ac3fb21b109be0228f6f052a03140228f6f052a039c86c80e11e1a0394855807f0092426c86881ed03e657140d2857f0afa421c13790e50cc609446d388be852b01147b790d11c4a388c14a840b0141015602a8009000e0014001805730ce554a6d3cda70c7642aa14ac0451ede012484d90d11c4a388c14a96909b4f18dc0228f6f0092426c8688e251c460394107828d05aa369cb4892f50092426c0228f6f01ca0a347118e2521a2369c2bf80a09b4f18dc024909b008a3dbc146820f01ca0b541338f0d008a3dbc122800300ae016caaa90d1000e389471182451b665a4412e8da69b6709141328da78362421a52ac035008a5902514d4092a8a5d4215ac279056927d698694e903d92206302983e8fc3140cabd4765840e4e1a1aac1e500020dc4348867d06aa1d947378e128ecb0d5400083710d2219f46d3835503ca017c00083710d221a4c2a585510216153c3b28df71bb603e406980d11c9a3904a8f8a011bca38eca2e8e3d021a5514b4047df80020dc4348867d08e51d96348835500020dc433e8e6e8a9f00f42a8854f14a90d5600083710d2219f423883550eca03640f28e4d01ae0d6c74247658eca0d5406b80cd0fc237823b2c0cb0cc2559a1aac69100020dc433e83551b923744b1a847086ab36dc3b28db30fbe372c06f8dbf1cae36f46da80f903ca36e403083551d5237023efcdd10eca0ffc6d947659b6a00041b08db703ca36e403180d301a2372c6df8a011baa1d942aa8dbb06aa2e6a3b2c00106ee1f643b2955c83cb079406a80cf1b6659441ff8dd083cb220406e80cb03ca37ac04a8e571cee1f7c2a8854b2a3e3994a90824501711f7e06e81e51bd6013401e80950fce03dc02f87850ec2043470441e58002033c4fa8dcd1bd20d844408a011be615442a5951f1bba155401e806301960794027878d077e05040448377041e1f446ef87db2d391e3600083710d2219f423841e5819e37a40008881140237cc2aa86850d22152c6eb81e5077e10c46f6849f08f6062c69041e5819e375c0008361110228046f9855500c607946f6847b2db907960678dd70002155444080610196152c2a68de51bbe5a742b987df14521e349ae81e51bc5373606789f507ee37ba547c00106e21a4423945cb8d760b642e549f5812a0ffc44080cb13e928061e08e6093eb03241488eae9103036c4fa80dd1d0a1f861ff8e8685eb07dc1048205096500462a5854d0021003606d818c8003003475d80008027004caae406b873e4e22032c3a32711004e3ae96be8003003472482f50002004c76981ff2eaa39e2009c00105ea01ac000801303fe0bd4006977f151e1f8473b852100c91f86baa82f4896717a42a585d70aa2384472c406580ca01840fb854b0aa25d546fd8dbd275a072c12287e080270004032806103ee0bd4006977f151e152c2a8964b1c1e004c0e58245096637543f0d5592d7d1dde0728e7089670bd4000806b8026152c2a8951f2eaa5922009d7552759000600088811d82004c547800d2efe3b1c06e8ed32cce382c01b95750eed004e000800d2efe549c547854d1d9e12cc6e68013251a1254710958f2c8d004e17a84b31c3200046e6800d2efe549c6f38ec1151e0034bbf8ec701ba152c2a78381010a599cb23806b2b1e3a7c3f087471c4238cc009950b08ee5b1a259ca8f001a3af4bbf80011d8e037417a95270a96153cb33964707020ec46f38e9f02ce38ca000c2f5001a5dfc54780010a4212cc06d83571d0912ce54782f5001a5dfca9388811bce04e425984b5806e562a259ca8f00020034bbf964680033af4006977f2a4e2204713854b05ea12cc54781390a9a140c71580011402281c2c79755096938ae6f393689c4f0034bbf8a8f01ba036c6f596511d0a3876b3182c12a691dde3bb818d151d386601b80351b69379ebaa8e4a91033a3400644b3801a152c2a79493151e04e4006977f2c9612cc6ea8ecd01ba549c762804b006a1d043ae82f52612383c23b8e272e9e04fc07b812089673b140258a8f001a5dfc76680dd2c9604e4a938e0f006e12ca17ac00d2efe549c547854b0a9e38c470e8e1905ea3b4c7668dd52c9603747078381006e0ec4762804b09674c243a08e270eba379cb538e3885eb003470e8e19151e38c4bbf95270a96153c17a8e971d2a37046ff852101ba00dc1c083b11d26012c984874108f61d7470a96a71bce38aa17acebd001a387470c8a8f1c625dfca93854b0a9e13f4281838107623a4417a8ec71c16373406e81670e8e03ec71a42f589ce1a4c2a5867d0d9602ac29096471b963afc0b38e3305ea03ec5e88c0117d612cc2ff847911013a46006854b0a9e3af41c083b12efe2a3c0258ec11d7e14847484e9f81f61d1a70ec5e90a96175c2a6855103ee3874105820503fe396c73696650395) (ReplayFast.packedGroup 6 0xf401f8979002e4af444e8847130925e601e803f08a6211c460496fa61e0a6cc29466fa59a4a2c3374947910e20742e748a58d7657e2350c61b0c7d19460238e728aff00f445044fb8d3e4f9a00cc01909f6251c2bf896f0d4115fe2bf85030ca21aac2bf8653114a4aa4485496f8ca21a04a28493d85464c3414e48a58ca2006427d893d09da367c35589048ca3251c27d8651125a0064a6e86a1931e005c4ad4651914a15fc27b86a109f624f434d896f12f21944485833929ba25d24bcc8a50afe13dc00c84fb0d5e010443b88190d9a1b3c252830908e21a54c28890a92df006434d86af0082352c43b881912de1b32452c57f117a13dc49e84fb007e01042c59735114a25e439189bc92f300642768d9f1396166439189d2914b010401f858b2e6a15fc4a384fb0e46229245ec041089612dc23848a59472166452f46a18d421c8c2bf46a1928e24f42bf8019007e010403c807b0d425cd4353856f0b76184445e88c50c3613dc4538943266a229227bc041089a13dc23946a1933a25e435088b0933b1a8445e49798afe010400c84fb2a4625be252850308d9251e390857e89f715fc281893d0afe0064020865313ae13ec518860f0d4e37b4535847308a6113430d894313e113ee2bf865313ae24f400c803d0082251c53586a30e3a13ec239845313e210f430d83c92bce220c9968cd909a5251e49e857f0ca6275c34f92a927c227c24a1c3c909da1ea249ec93d13692506357804108da194c252899d26e21b322bfc57f1bf624f600c893d002e259ca6e88fe8aff15fc6fd80191bc6250c00b897529ba242a2bfc07700f6280c6fd857f1282130422584a50d3a0064357896f0d9a218c43092ad2516352c50c86a3138a28242a686c5128e005c4bc87ef122527169a1801892df162c2c794ff1411250634e8019008211b4273894127ca367c43889c52516112c238867912de4d0c504496f80ee006c6f749418032010423684e707921abc50c86a308e210f4a3584ca8aff25041a0857e928337742bfc57f0032280c6fd987513fa0f2435785530e0622144418819265a4fac9f6843d13c225bc2c5858f128238424b7c69d00821b3425284710d561a8c4964941803253fc4b780171281278637e807900f616f44c289d31af627826eec019140637ecc3a89fd1c32377452f4e1993fa4fd4170871f1259384638f8a4e8aff00645018dfb30ea27f42bf93af1bba23122bfc57f1179382ead396228aff15fc52f49fd8032280c6fd869d0d5e154c37e807900f64f8441c95b529124d0c0a58e0b1c224ebc2de89fc9c2337ec00c889b002e4dec44e4e0b94060064a44814b10724dec7058339101d382e00c882f127537ee5018019015626d46ee8a6b09de519c438928b105e25526d1c66d261d280e00c86fd140637ec5184a0380321bf46d18dfb1405368e00c86fd1b4637ee3078ded0e4937ce21095ec9bdf0e5ca134da3934e368c51c8ddd8d4637726d1d4a910e24a2c00c882f1295287e2c98a2693fb274c4f0d4ff1af126f64f5859913c1006600c89bd00f201ec6f789fd0c1e16f46fd801914de28f434e8a670bf237cc03a803d1b4621a4418881d311a1c8450f843b0afe10847a388c904a219126fdc0191bf629ba4fec019008224d43558e0b275227f2705c0191bde299c5378a730d3637cc6a588771032368c6fdc6b512c1368e49a86ab00821b3436784a5061211c434a8da29be701dc03a803f008201e403d858b0b325cd49b74def803237bc35589349bdf00644de80191bde29cc38e8ddd80ee010403d8df3089637726f9c0411bbd37be00c8ded147a379c4fe84ed126a58f4537869d12c2537442c89969bdb00fc02086a71bd718242b74de7a552378a27dc44d00821a8c27d4de389fa01dc020807b284a11b26f0c253233513ee27d84729bbf141c2394ddd8982141c236483b90764fb26edc041275116162fb86f280330064020846d00ee01ec38d8dda803300f400d8019008213f4281858502d605841a393f50d021a54238807700f6376e1b184c0936305840b545858a0e13f427381650d424dec2c2898f118a27dc4dc815304520f2426788170f6e24b435597f905ae0c9a2c2c4e709fa140c28386a102ca4dec2c2869b136225e44558859128d26c627384fd0a0e1a840b2937b0b0a26c443d873b10e24b349af81870a4a129c6ed8ddd1bae531c19c889a9bbb0d8c4b74ddb86c627026ebc50d0ba253422c2c98914d623044f889b502a608a4302833925aa16149fd49b18d3626c26e6c17d2101372e1ef96ee9b93010435598511b831a542394dbd8cf21a1c2394db78d2a11c26dad0eb1f0641da6d3c3a92b1d28b609b9038936352a4a6c889e935325fc307898e9343252c307895a917f17f430288b091671a6caff48a1832e05d2350c2c12f39194e02084b708d9183e350860e8ca34a444d0457f8462184cb2f429580a201342f785e3054d09be072981281ff09bc86882950c1236d407f90d90092426c6e4826f052a182497c90871b7a3c341ef88a1135209442aa90ab0ca6439207fc0492136372413782950c124be48438dbd1e1a43441d986590ca203fc85590e5219a09442aa88b2852b01147b790d1052a15fc8728da7117d15fe5168dc91b7a3c342bf826f008a3dbc024909b0426157c2b090cd210e0f7c45082512156)))) (q (q (ReplayFast.packedGroup 6 0xd841ce837691330e9401d80dd026e1d0244ac035019a1cca3cbc6e705c258223b3c08100fe16ea369c3bf1131183e1d283ad24b915fe01b80351de913de35984a72bc10c7e13c91c484fb1834138826b0bca06b458040a788424fb49af8821310d01ee06880d71dd901e601c951480ef1aacaec4075847a031c05340418f7e1edc40a887d09a2170c379403f84760a7a01ec34f129d007600c804f0ecd006e01d83df074a506a00cc01b0d56006416b97f88033183c01e869f0bfa006403a84f7003a2344115831f003a01d401f860f067215fc44d401d80ea183c00e833900f1007636986b5007e0c2400d803d0d56006403b801d008201ecbfc827d0d2a15fc44a84710dee140c26097f111711dfe2ea85e504e51b4e27b8075007e183c01e869f0bfa0064475822b063e0ce4460857f86ae5e7203cc075007a183c9de8871259a15fc43b8819007e0c2403c8019003a07b434f81e30d6a22bc367457f803223ac0f1895480eb01d427bc4e704fb006c35580411b825fe203ac0750c1e519c01e407580361dfc49d89890d6a006446984f7132e00fc1848079003a07b4307803d0d3e151436c86ab008221e443b83d910324e54bb0843d07d65e9c2c594bf0da500fe00d803f05e100f63bf803d13121dfc00c803d11a6010400d897f28a6227401f95870c122614155861d0d5615b42c585f31276183c34d86b52332575427383091b9100f600d84f7003201dc03a803d003a00fc020807900f622842bf945326de5e740f6894b05e2211c15483092ec628acbd3861d04fa289a2bfc8a10c1e006c01f8041115615fcac388b10672252c0f187b710fa28c4b49860e8aff183c00d86ab007e01042bf88b10ada226c44f858b11821a6c35a82f10612376c36788a710c64ab46a5457f9156183c19c88a10032007403c81ed117e21342bf88c503c61edc43e86ef0d361e5c51848c5929618244a8457f80361aac27b807700ea01e403d86370c3a0aac31f88e70b164dbc51897a70afd22fe3078d8b255a078c377869b12a9228600d80190082237ca2988d5112a2284307833900322344bb4860f0672006494888ea9157183c00d803f008217ccac388be8f2f00fc020801b2b0e1824307869b08a51dfe4ce801a8c1f006c355803f257a183c00c88ed0f2e13dc539803d007e09ac462877f05561c6452f477f8c1e26e4020801b0d565fe434a898f007e11cc3cb803d04d6231427e89f70792140c03b807b08e21304303801911da256c11586df09ee29cc00e877f149e18aca2647978f2e183c00c84f714e601d403c871905a91e5e307801b0082514c3cb82cf14bd225e7c6827922791e5e307801911da25043078a390c6e01e403d85bd0c1e0064476861d09ee29cc00d801d00f226744c781ed12b608acbd38797149d09f635e827c8037238c00c88cd0c1e24b427b8935115601dc00d801d00f20d441a1834f2f3a07b447b811f11f2225c9c5909e91c713dc49a871b1226183c496892700ee01ecb6489050982129c47186c12fe6242c9f188fe91c7249c455892500f201ec48f85bb0b264952464c08d273d22be27b801911e2162c2c797a711c522ae27b87191269183e38b860e8aff15fc50f48a1803208ac11488948ca71acca09460f89ee24d430784f7147a29bc34e871f14ce16642fa801911e2187401f865305e22324184896105561ad4aea457f8b32163c52144f789ee15fc4934897924a0aac44b457f89ee15fc45588a105520aacbce8896915722ac49248a189ee228430795ad123113de455857f0c4613dc01f8653133a0bc418488af0d5e259c4a889a111361a742fa8599055657524b3c8ab0afe13dc00b8985113a60b44d448af807e0bc44ce86530afe188c01e88c112aa262411292cb06b222ba4a0c2a905565e7446248e7807e0104b99856d0be65dea45ec6ab257922ae38f88a189ee00fc49686ab257a256c4c7801714d515fe2bf89788ca700fcbce835705e115fe3558019007e4af446888d3002e23aa27bc4f7115618dc37486fd0e4913de020850308da129427b88ab0c3600fc4da869b1282548c2c59735134d13de455865309ee1a64c2984e70afd13de32988ab0c3600f427b88bd1286239cc2984e71141239e34d89f0917b13dc45e89c11a961a6c4eb46538ca64aa4473465392ce1a9c28188ab0c36250c020846d0ca612944eb95231395259e438928b1156186c45e84f711ce250cb1189d691cf21c494588ab2c4627c2455c8ab124a006445588e70c46259c3558975117a13dc4e9894313d525d645584530d361abc00c88e70c46259c506944b27cd22ae6f68975003223344d789751406259c4de88b113c2220c9568d4b09f622aa4f0d34d113522ae45392a9115526f64ba89bd044a188c4b386030db61514504929311062782504c3c91bce242a4f0d34d11ed25e600c88cc92eb26bc00c8ded133a25d44f0889492eb26bc4b38ded133a180c3118975116225fc112851092eb259c4ce89790d3e15143558603277e24ec6ed86bb293225d2501c69f137926be01e803f108d259e47f896712f226ba4fec22b1afd25e601e803f108e25e444d49af92ce25e44a8496791fe26bc6f68019133a259c4f0c8df11a6234434f88a492cf37b44b34511867214424b3c9a71d6e259a4e2c6af2fbd26f66f68918933b1aac9d849798d56) (q (ReplayFast.packedGroup 6 0x26244f2489191224aa450384ef13552246448803b0072263c45b898b1239263e44889a689a322444d584d113ca26744cb898f116e269e19c83eb134313f4493499d935613444f284ef2552281a4cbc9ab09a227942fb803500761bcc43c873d07ce4aa42108a06931f24744d584d113ca224401c803b25521d2c5038a2509de5be24c3c03500725fba268c637130e0fac2fb8035007200ec27683c907da1f8c3f5873d26be1e4443c8d4b0cd2134448e814b05c25dcc19a88b7044608ec12c82ab11c1261e4c38891007200ec19c891d116e26ac276898badf21d2c512498989da26aa4c3ca410bee00d401d89ab0f3713b41e486f30f360fb24c2c031070125fea9087850ec2557200cc01922c925e600c94bc92eb006450a496780322bb23a5c0190e95216e00c885a92c30064c34495b803228da4aac0192fa1254600c985684ff006413f494d803261524a5c0192f09250600c978888b7006422d493b80325dd249ac0192e1124b600c9710924f0064a1b49258032589248fc0192c05246600c95b092270064a30490b8032517a482c0192a2d23fe00c91d891f300649e948f780324f5a478c01926ed23b600c927c91d700649a748e780324c8a472c019268d238e00c93548fcf00643f348df80324ba246ec01925c900ce00c80328113006404448d78c4660ca46ac2532635234e129824f1dc12346129824f1e49233e00c94bd0fdd22ee2fe869d268922e63719802915b0064a2f814b294d22861529566912718cc31581ee9103039452d485d806e619a16ec03905b901ae025806a856b034415a48578d2a303a0fcc03903f11fd634f87f48e0b17b43824079809601e2053c4e9014d091e37382468deb181437a484b8d36325213dc69d04f501d61e8807484df0a34137405584ae0152422c455309920ae2898bf683b70d140ed401b868a006a3f7c6ab0fdd03fe02380fe8ac71aac2b1481b859e5d923fac6d90fe91fe636e88448e0f1ae4a1847058bba505a37bc6bd0ded169e35597788ae71b1466043f98bb6601a1bac6af2a6109ee3579748814b179c052401b84621c12007c3df06ea1d3c0578003001e006a035c0dd00d5075e2d393e4817f01340298411118a02fc0eb8517079e104cb9786270c5a09ec50788e913aa35e4383888511061e9c95683f92bbe298a1fcc3f90cd6533c21643f9a7ce26ca13dc0bf03ae014c02684110a2e0f3c209862d0c2e1794b9788c500de01b4038807304f60fe44e388dd14161ae43838887110620c440e92ad2512286c2fb86ef0ae628142c685590d425df40d682a92e4622b22b9c5f70ae625f444088ad103624521fcc04d00a6231405f841103ae145c1e7972f04f60fe49a18883255a1fe4b61814b02be20ac944899290574a2447796f512bd1fe69f388d72d86052c0af896b2dea24fa2b9c15f10ad0fe605f827b03ae014c02684110a2e0f3c209862d13a25dbc44192ad07f229449f389ac87f302fc029804d0822075c28b83cf082618b44e8976f110e2074b9788e50c2e26b421085f90c820aac3fc88ba84f702fc0eb8053009a104428b83cf082618b446286990cca09ec505930f11121cec1fc86fb14a10fe62b989ac84f719ac05f81d700a601342088517079e5cbc13d89c711ba1c1c44287a7299e252213dc053009a104405f81d70a2e0f3cb9788c50cca4c3c444873b0cd609ec2b988d712061134b6197cf02960fe44b54573884213bc45c427b84f623bcab688ce84f71a6437d866b0cca5b0c0a5815f07f2264a0ebc1d7255602fc0268053118a09ec4d189f3105613bc2b9482b984215ce94489fa870f18b4bde4385a68620bc4a6427b83ae02fc0268053118a0e1413d881511124d0c41794f5070e18d431688e4870f07744a6427b817e075c1c3804d00a623142b98739099e0f2413d45738dce013402988c500da013c0a585731f124deca0b8353066515ce026804f02ee05e47b64387809a014c4628385070e0f242b9898b0d5e582c38188b9107210844c9871f130d15ce0a994f70a190e1e4b581532fc653dca4d88a0870b13a4275827ba51226ea0ebd2ab017e013402989df134a075c507862708260774505827b11ba1c1c38f8839143509ee2f782c9279d075e026805303ae18d4b9782950bde0d449e741dd8d8a5ef20ebc0192556277c010801f004623740eb8a0b0c5a612a0ebc5f90c360f2436d85470e0e221c42e881f1436089454088ac822f588c41591a4817f02fc4df4115809a014c46292c6817f23443168a570c4e29a431a88f31126288c0268053118a108413d92ab13ba02fc27795df14e902fe02980510086013402790d7239e49a47e88115022e07740eb8385070e02fc93f427b91a2189c53485f9144610843168a570c6a23cc30b804d00a601444ff86dd09d20f248e792691fa215cc13d884b0c792346511804d00a6231420983c50bde0f3c4df89ff09d24a2453a8a71295221c49af850d099e266c0a594d312712336225849e918b17542ed8412918307ec9fe82b4917f19e433f849e9173013402790d71fa205ec29348b1827204dc36848af8a36460214dc29b2edd22ae08095eb28211036206987085ef1aac17b48a78912525a24bc13f023e048c24b95a0914319b433a94f90e05019e129806680f30e8c03c489f8cb2185244ec19f2c2a571416089f49137) (ReplayFast.packedGroup 6 0x156634e87cd1032156436781ad06120bda3aacc771872108462f474981520aa495f472794b202e2383c3c909d2133a30bd5df0bba1d2220bc08528fd0b6e10c821f05ed075e30c8c0c813f105c30b809f0a060b6c65a8c5f09fa353c0eb843d09ce02ac34d85c68c2f105c16d81d7013e1a5421e84fd09ce185c6768c39191e0b645ea8d110d361fd43fc8d030dea4d945664617882e0b6c30b81d7013e13f434a84e70e0e180c6b58c1719a24fb440a887b28ce1bcc6cd833926ca2c2a383d4a90d36129c43b887110324d7c36893ed06124bdc5f744178c2e075c04f84610d0e1a5433f85030a0e13f46898d6d1b124fb440887b9103230646d892f72a5e029c2538309070636bc38386d4878f17e421083c685b7027c28382db14ea244c4e98c1885b7185c04f844b0d0e1a5428184fd05b6013c02889630a2e514408c909b070e5d1216dc2db0c2e075c04f84fd08ba1184225843d0a06139c28b954d1216052c0b281670ee61c9c2668c391022205c08c87b90ee2437478690cd0906061420b87552ddd1dce62a811921ba129c6b54727a7da205443d94a910221ee43d380ff0e4e31ec08c95f3293a1cfc7fa90cd060604c40c581fd2cfe596a393d3ed102a21ec3358d4a85b7185c0eb809f08ba11842258695087a140c28384fd1b12288450e8a2319f2353c62f83c90a2e55344859451279204640a5816502ce056c5bf88111fea4374c2c90811e1a433447187a70f7204e41d3808d017a5a840cc8483031a07541b08773060e0b6c39347078b163654c128d9c8c2f112c04f84fd1a3e33842838d430a0634ac21e861710e24d7c9f54617889652a46a041d7813e112c281850709fa075c6708d1f1a564f7c6a141d78d7e027c2838c7d0cca027c28184fd03ae33e49f08d4e83af027c27e86bf18aa1afc9ef8c38813f112c27e870703ae210404f86b9178a4f7c5eb409f8e0e21040eb809f08c2112c21e867f09fa139c30b487595160ce45da461797ba2fac5e88617128656d434f861f08a6300423e8c089083027c73a41d7813e140c0eb80aa8537187c4a141d78e0e027c230844b0d2a10f427e84e703ae114c30d88ad29c60a6c34f884128a606fc4cb89f315c2238c43a8339194a056c485499788c213f40eb845309ce10f422588ad05361a7c42094530c3617dc9b194432b6a052c43889b71592242c3798339191521064208d5485375814c29829b1a3522b633286b90c2e346a420d5b519fd185ea27960727be33720ebc44b087a13f427381d7136e33a466e86b9115a5f8c64541d788c2112c34a843d09fa139c30b8d1b18a21ae44208d550d3e1fd40eb82d916de5144652484193e61a5497b831529c6085c348868d0cfe1824c1281bf0b5e238c0448193016605ac31397188c2f1a1c21e867f27be513c41c869f26861bfc30b883f115a265c42083eb08fa32ea4cbcc6508fa31b241fd7bd14951c1e283809f1a1e13f42838503087a027c0558707102a4fac6b447078896141c444947d1a7d11f62d49824813f13f4283850313c210f422589970d5e118434384e72a22221444188890f722064996873b13ca129c292852308fa11fc20d83830e0e027c0bb883e813f129c33f8ceb156e359404f92df0b16163cc128d56813f189c4fd84510d221a3433f869d1aae2fb4304856f037e23944ad88e3013e104a383c6af13ca129c292847d07061c1c6758d5f156e18b42c08d650b1616a4366869d1aad1c1e383883e93cb35349da8cf6932f347466f8d2927d620544cb49e189fa112c28189e113ca1abc230867f0a0613f427387030d3622144418819255a519c9f2985319c633946738d6325bd27ae00b8c4a93cb345466a94a910e24a2c4178c3a93c3139c21e946c93af625c23749d3a8b20d3c98149cf8c3e186ca6f485d8ea65b5c3238588823b08c408e40058012001c002800310ba554a4e5c2f705c607b24e0c0f92cdd26f601a80d7271126e619a959d0d260ba44ad49af8792186c4d795e6936b5dc444349afaffa221a4d5c007002a5b6a4d4c98f0e0646bc40a9508934f085417b499d84760d04151498f91121c0c44495c3131e1aec216498f8e3e2224a88898f2a1e31e24c7c8892a2221ec275898e864319d419049978a0e2224a8884e710f6263e38191af105e19942df86ed18f1262e1e48d4b09da58024c4d6a50171261e1e0843a923b140c470c687292922de170936491230aacbc547eb8dba4de23f2c7e522f2146c8ba47e58a3a1484934479b8bf6261a26ac035007613523c8c4ed2a191a9617488e48c7304649a492d28ab703ac16a425bb0fa5cba12cc25b149a096438b8a5289ab10841f3425984b6293412c89e50e3e290401d9741144a045c523425984b2096c52689ab09d21c84503425984b6293412c98a71449096612d8a4d13560f2435283eb006a00e401d85ff07da1f943f587e9159e1c7c3e68791116e29042ad822909aa18e412c46a5923a096c52685d18a0e1346a2c834f0d49096e01a803b112226ac301825b0f36279212dc9ab0c0622442688a410076000401a80390dca0f3c954844d140e13bc4c488790e7a1e3c1f685d104b622dc9ab975f07d623844fe8a1714a526264d584ef0c061bcc448c89113ca00d401d89891356180c1e483ed0fc61cf49af8879123a291c9e489cf310652a450349899122))) (q (ReplayFast.packedGroup 6 0x4c2c34492db0b0235cc6bf95c49ae705d46b9816e9aff0aa431b85030a0e35ee1ae83450e4935ce34a86ab02ce025c23983671259176666c85d899ef1aac0b489d72db2525266cc0510326063c97b82f125b61a2434a930b041a16040448967076252b252ec08f14fd2706281853f292917662ec8353241117662ec82a9189227043bb82ff06a647224e0c353209d04f609e954b023d043e3a7875f021d1dde09994148bb3063caa5811f06a6432a0a1d0170ca2420a08dce0d02360d3c758411b9d32046c67b8ecb0a42147c7688ed50d1e4bdc0a194971c49050e75281310bda17644e0817b02ee1d8c7588df11c6e1ed43bb81671d1209c46e9825314ba4b9a08dccf70262336437186e708ee3b2c2908ed1091a389407c966f0eb6050c0bd811b1d6237c417f8349053239ea67bccf71ca5358e1da848d1aaf05042604d2b806e383268fc65d0e4933de1a98eb099d717ac2f0841499c71b8c372851699b317842f5840e9983098cbca4cbb809201147be4c958096012489a4c499892325410481fb2375325662491b103fe4782624c1fd0416081c8db4c0f83fe082c898489da27a07f48aa4899808a3c2486090cb2186023410596cd271e226242fd3071eaa083c983889d03da537435582c125f204dc184930d2abe379401b885f0d12303c7b380472aba1d840bb8f771f8630842b385611f723f1410596e8984317c426d9798981f083c0f682c1260e2274184885f2a964be416381f1261a557c02889050d2a1a242b385610b0252b4604c14112cd2fde10597be8a5714ac20b4b358cf21a1c2384b01824a047c285841695f70a3457cc20f03d92bde08f813f027a0d7257ad1df241e18ec90d46398d7218e2579c4a729392bb6362849e95cf5324b104add861a0c0c09786d0848f0d04a2882470d4b522c3524ad1a0ca43ac0bd8f76958b36d40bc81771ecd289e55b8a2702ee3dba55bd0ef144e3e2a55ac12b0252401a552c1fb040e423253fd7cb015929ce099874694df0e940074a6b877210ea533c36f0065297e0758d7294b7164cafd43018bf2207439e83e5060218f22e5c1530b95294e1188a4f8a9618442f8451184521442397d2cd25160b643974a4d8c0a3612523d31d2699290e22584b908e11cb636e842107921904426932d0e5a4a4a00cc04d0031290609a81390276402251ec5e10bd6104a51cc027019128de04e80a3054528c601b964e94571594b8695609397571410989ca944f05e46e64a258106613a510cf7321ce05ec8304a098052282250fc1a703e1287609981371fc5286692791a70aaa48fa50bc1a70b112856887911107be3c4a507ca0f1dfa035c8164a0f81b2037c77c4a0d8aca5742504c02705d5281e02882130111281696495c293c3068c0e748d18452528221bc8d113c110c621b84310111280e2ed85d5009a014c20c49fd9e7a27de4fb824f04ae3cca4fbcde11e4d1c0610581370e020c424fac25713e315542ac49e58102021c16a49e1a346094479d48d391a63e3c1288ee6932f61141f54975a0d605ec7bd494d852e0fd42f8490b8c4e586245ac23f2a7122b627e8855879e5b0a420c15328411ffe33788708ab31ffc57d88b5154a156457c87210e3e2b9c57a8af70c36005c55a894d15ba588442a888711061cf49968ac5079217e421093eb156e0f9421e84a506e2141c351846a8ab31ffc57d8aa5116a156456e84fd124e2ad400b8af68ab321042ac8af690831ffc57d8aa5116a2b9c2818af7002e2ad44938add10822b12435c2e30395156655287ff15f6215435d869b25421ce40a587ff15f6005c55a937b14fe15649a648418d361ffc57d84ed1a96367c4388ad125164cd49a18af28fff1ffc38d8ae68fff1c5c38c8af915ee1a6c4358ab50ffe5294438935f259a21041a2871314fe2a94a63932515ba052c530484192161c6438b8af915ee1a6c3ff94a510ee20643dc8af5094e4b7c650858b15e6231c36083832a5e5fcc56e47ff8e2e2be427384eb10821ffc56e486b8e2e2be44358343115a242eb648ad0915b22b456e83430e2e2be457b871915ea129c650981b15e522b61a1871715f22bdc34d871910aa529443b887110f61ee49af873b2d922b4421f86b3094e4f6a435c4ef158921562748ac48ff30b64a5981530ff12106275844d15b91fe607787a48eab081c9ce457587a625d22acc69b11064ab46a58ac489f3177496344798d664cdc40c84f90aea11e436644d18ff21c7ca6e84d10c2e1c5c3708c5518ee2cd43908c5f18721d5463d85f90792187436e82e105e6029c62495010f2e1ab463885470b2618f4427884d0ab24a4c6348225116e2aba3fcc4d10e2e2eba268c72109a11fd61c9836e8ee70e4c20944d18e2e1c7c2688bd51a22537417086b50a0e589cab6956f0be61fd237cc6212fc100f6170803d28b1134628386f907921c7c38b962709a22fec60b8c05182613a421080a70d6a1a742ff85990d46574c5f08371089611ac25295e110d6148a37cc71f0c2e1c5c6b58ced1a9e2fbc6b386b529ba0b842fc8b730df2589cab78d590ee62b9237cc6170e2e2fbc38f8d670bf2108417086e10df21fe4c3d93308ff3139ca6e87f90bde274a3fccb730c3a0bcc2f892ef047e2b943c982ab1ac2190442a873b2fe2621c68f47f59a0634345ad8acd0ee716642ac884f1121) (q (ReplayFast.packedGroup 6 0xe355863700d618ec00182590a0623240b2816925ee1a546e49037220a3cdc8ff80fb021e019a464c259000601ac31d863716a640dc8a7813102221d843a893d909fa5164154954b23fe2dac0b381611e6e022c4644b6ba29e44143d5817721612d4e31b825916a6140c00184fd0a0e0aa4433c16b2a960d74159956701ce4e6439287132f250ace1ae92f70d2a1a24178954b082e5164a568d7b0e4a0ee453595c50c621c4c07397a7023e058424e886684b30acc035863b000609641a99202856701ac31d800304b240dc01b8209229e4f6409881110ec201949058d7325ed0196025806484b30acc31b82590d564bdc34a8dc891832304a4a42598c6e0acc12c49c182620444982800c85670acc5b588c113812dae035863b000640dc28c914f27b261e2159c541056605d25a9c5030d563784460c69525ed17667818f1b0b0f0ea4328437781ce29aa159c6ab25ee0bc40b78695012e5254239971b097e0704a66972084eb1c4c82a4259a5ee1a543d9400384b201ac104863b05521aac31b92f705e21a542c3813302221ddc3b187b50622164c36580030a06141c27e800901960abc13a813d19b236d450742759af61c94ae297a716ee2e3c5a9844916d500262838503026604443b187b50622168c36585990ec21f543ae803705e2552c31b82752712385c0048377056604f466c909908c6424a159cd7b2b8a41c49cc9138800701ac1048587026604443b187c90eee4bdc34a82590c760aa43558637292a11cc2ec8003019603441598a6b118204f466c8a0f941e0bfc1a991c2941f0d4c86148c182de45647c3833f28221ba46bd400380d609642c392f70d2a52542ec86ab08e6082409981110ec61ed418885a30ec21d443ae80370c7618dc13a93891c2e012c00188c10f6658b409e8cd91e0a423c464c2530159230697b88c1027a336484b48c19ae645d22ecc2090eee04cc178863b0552065cc4198bf177614ec9ad907b04ea0bfc06891371f0e0a64ae24587a5ee1a5412c806b0c760aa431b85870bb2232446080cb1b0a283a6e4c1931b6b10ec5358ddc91834bdc34a8587119223040b5819306a6412c6c2d56708760ee4a5648c98d5605a46f0901091830aa42c3820902ca059c808835d20163bd42bf88c104a63f8c023812d0e02404c2319567201e039c1d488c91e9d1c061d7965c8bb318dc035863b25ee1a5412c85870d5611cc38085d902ea0d4c825817503264bdc34a949512c318dcab34701a5ee1a54355847302de05ccb168353209517660b1962d2021161e97b8695032e140c808853b2929096609b80db030e01ac104863b0d5618dc97b82f10d2a1764023825904ea161c0b58de102ee3ff213ac1110ca21d8c2d182748b0f552ca2c94e70b0e13f40b3820902c2022c04e817b1eb23d4c76d871304a6576c13b83488b0f18dc31d94e725ee1a540c387b3030e05d404b92f70d2a0bc4aa5945902c205ec7ab804d01c2598c47c829704d2258212cc689026e061c28c85030e0235cc2c985a3273a09642c0930b0b0d176697b8695030e01ac31d82a90d5618dc2ec816f02d662fc2838de11b0a436486187130e49361631b81870f57552c97b804f02de141cc5f816b0e4a0d746bd87130e22598c6e445d9a5ee0b5c09b80db00d608240a585d9006e04443bb87610ec61d743da83110d6a168c70b9389008a0c1c3d5876f0309176697b86950d120bc4aa5818700d6082431d94590c6e1764a7388c11fda3fc43d984fd02ce3bcc1298d851fce014498592db2b8a160413b83932bb6022c4964d8582c2022c04e95db04f23d2a6bfd38f000602b2460d2f70d2a1a4c34782f12a9651649cc95af292a0584283802b0e4a36d438897188f671aac0ba962d08e517662819883292a12fc090853b1fe10ad614c817d1f1901ae2ec94590c6e552c0359155207a036c09881110eba1dd40c682b5216e05dc0bd921b22123ecc1ff809d2422058428f84d724310ad628c9399023e485420b8521242101aeaa592f70bb251641038d7f11820ad428c806b0f661ddc17f913d02ee43e23d9cd85202d0ad609682071bb61ddcaae82ff0eba44f43ba800c80d7081c31b806b09fa059c15a87772aba0bfc3b0913d23823cb43a880db04a602b40458160856b04b402382070c6e409480b90491bb63c0417f80db04a600d497396890f660e6c21387a120ae0ad421d80e71eb501ae09682070d2a1aac0ba84731ae658b46f180370eee557417f8761227a473403591d29bc7405c82b905b0a3e376e1039025202e0bfc9c348c18bb218dc4608dda9bc358acb168ddd877e11c26edc16f0a0e62fc0b592f72a960aa41ae8d7b0e4a1c4c38896631ba6013c6e44dd39ee241b40bc90829b93047c20b8935082923062ec82a90c6e23046e44dcd81460a826e4c17509fa141c28192f70d2a1a4c344868f05e2552ca2c86ab06ba1c94388871302c25e6401590e51b6b5a1c08f94ad010a5c3a460c2070bb218dc6bf88c1026604443ae87750ec200dc97b86950d56059ca4a84731ae65a1c84190d301b601ac0c690db0a3258b26cac71308b660526b9c0531ae5230697b86952a9651648128ff7202e412402480db026e047c0929399010a01f4c4194952b5e41640b3843b02c23c0482b809d006a094c1d588c11eb536160bb90009aff176497b805105e2) (ReplayFast.packedGroup 6 0x1c9410f86ab1ae6538c3a984710d2237742bf80731b0e538c3718003017200a4a9c85611bcf18c44c44ddd810201b405997631b2306fc4714d87816a06ec4714d8581a23e1a6b9c21f0d2a52b41de92a32ec615fc658837d192b02cc49648078b6e0f0cab59021028e201c15881c7037e112c260853f317e025c4718a2b80da23e2403c6ab29c601dc344869505c611cc1ac837d02de025c019806d2f7a5c8c47c45b7a92a11b434a875329c515fe2dd8cb10111124600182a90c6e4bdcaa582f10d1e1a24349869505c6086415885030a0e05a424883c30b7a16ec39281c70ac20d741a2862b13965a944c489510549124631b800305e24bdc34a868f04320b8caa594ad0aca0ef4ab08a2b0b6e0094130826912090ac635582758ea611ca087c05307620222001c57f021e05ac248810f000609d40a386370562140c283872506260d3c29e804d01c254d4044942f0fcb598c0ed87e1943e4b6ca71449184ea0ac42818507000618dc1a78725056b5b24a4b42b182de043e13a810f000618dc15a9687056205d4281850708c61c948b788068563000c0878275056a5a1c158863b041205d4231834f209636141d4923e85630ad413a8003028e043c31b84910a06141c1a796871bf6493c06d839b209e04c44e0811108421d843a887e10ca20ac470c47e19e1e42fc12994e4892305d415ac003021e0ad4248863b1c6112461a7916a856b1aac0b38a8f04ea000c0a3810f01b60ad431d82091bce1f846c887e5192a19441cd84c11ae60bb41a792431d5612449264d73a9c601dc45e8d73302a143c9354c958d562a3c70f90cf1ae60ed4260848b2a0129fe3558a8f028e01440cf88e313ae0bbc26086c525b51f861a7904a856b059c001810f056a1f841a789c10a3e49623f2c51913811f861a7924e856b000c1a7904e84eb0ad40b5863700061f843f285070e4a325415a810f04ea4bf4403c8070c76082483d8f1d2022035c32848078d5638ac80b8a7f02863844026809d25da0bb496d819f11c64b8213ac6370e4a201c31d820904ea36141d7834f2491361609881110ec200dc06d8651271242ec7858253000909d613a904a900f036c4038e270ec21d446c289c10842148491c8f4904a602c26c2d2750e26493a403c0db20ae41247fb90591e02377412980470a420eac01a800d273a1dd4403938f08f602b4829905d0812361264ac2b51bd92eeea06816a8fcb05d415ac7e50fc2043c0018637056a18ec6c385070e4a2eec64a8e31869e458a64ac20901b638c40988d9102221d8464a911b02ee435264ac131006e32543898131006e0ebc64a865120d2433c2048ac49c633ff40bb8ff09777141c39286e30d562eea6c3c7e502dd0ad63f287e1021e000c355863702de141c39286e3056a2eee09f95f108961b0ca56837100025b2a15ace2b1776361c97e90f12106050c10092ed225a571415a916a9b0f0d3c4e092550a42493a5ddd017200205dc7fb47e582ce025ca4a844f08a22c045dd863b292a112c08780031b0e55ec23696ab069e38f482587e522c6364601b820901b604c46c847e58fca499a5ddc10f1c565254225957b08da5aac0018d8717760d3c71892550a42147493947e1821e000c28c850331061f84a4a846d089e1144719863b317e05d404b8d8716025aac71ec34f2096270483d917525fa45fc07c8e3588f64e82719c50302ea043c7158503292a1144227846d0fc2620c28c8003317e025c58096ab1b0e2eec718c34f1382413a580c051160138ae06d80df2305389e088955d026a437a711c0451ed127c612889f09c233c8406b8e109c43034406b8ede9c3302c47a14e11a25a420c790820104a25544328410f821e15fe1ac8002821f043c2818637082e141c001857f077e37ee39284c1069e5b226f7c515098137b60b58de7a81a000a53fd08322c23e3479080d114fd15fe001834f0afd29fe129808d14fd36d6073809d282229ac1a3952d02c132561d780ff27112dae0bd90e4960324b4019819f29c5290e0bd8ff4937b05ec786457f8006043c2818637148605ac58085070e4a50343d196c929061a2434394e3295a4b6c535928d0196039c5b5857f192a4bb45dd8def137a0ebc1d191769603290c0b5810f0c6e13f415486ab07fe0ff41fb8b011b6a01cc043839b077211c4a968687013e160438988cf005228dc0f78b6b0afe32549768def137b37ec0888761271226f40688ede96d7036c6f68b6a9b6b18dc001810f148605ac580850307ee0ff41ff84170a0e10ec0658db504120d3c6f6857f1bde37ec0888de70ec201947c24dfb826a04a483e4de782221d843ae80651bcd37be98b816a9bdb08246f18037026204443b0875d00ca3eec6f3c045248a0ebc3a04de39bb63d526eec12b02723fca6edc17b1fdd233e0b0948b11c6233a580c101160136d6065807f05520d3c39288c72d925004a85940316d62eea6c2cf5b011a3c025ddd2ed230e45f41d0814296d73f145a9c17b2195290e08785030c6e1aac6f0809f2c56059c22886872c5a290c20b8003069e0484a4183ff0a792b460d580b511c514f65628ad0821f18dc08780f10a7a23241df843a919303c4535846c8a7b065c0874259877e14f421d410f8c6e000c035c06b028e0efc29d95bb0f6501ae0ba816f012e52542368695089e0ee4b8d93650701)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94355835917ee4bdc0b9869508e6275cb8f8cf6804b01940e080c3299a000c3558175016e232412c8519097e12f451580891c3e0094bd186950a5e4bdc547903284b3019406194cd02ea02dc0e082590376232456786ab0c6e1ecc56889d71456051ca2c8d948f67000c03280c3299a07040ba80b71192387c12c8261037602d4567863713a6365418a834f0f661c944b386e3118e29fc0558ddb1c21365635592f72a960d7434a847313ae0e040128d950e4907060e0831305e12b460268e2911c52326131825890ff02d4a4a846d089e1144580838100e62b4212cc6ab29c60bc434a814700d711cc4eb971f01110196035806501c638a4064863706b6030ca9a817329ba065c1ac83532a963364bc181610bba21fcab6872480cb01ac31b819700ca2324074c19304b1019603580e906b60194a4a86951ceb0d6497b406582e65a1c0328bf78326065c0c786ab06b20d4ca2c92f72a961a544eb80892d6a02fc0b0982b2aed0f860018e3d06b2336462440658186000c35581f70626201c71e82f10d2a39cc0e2847307c239cc01a8e490ec21d4470c8bf71b6639d48ed813300c939d6b78841f0ca242a270ccfa11f5238647b14e73819a03647d043e1a05a40c41f08f509ce30eb410586509cdf55740888135214d0f861f08bf69ccb082c0074bf7806a0114b77874f0ebe39247f4902d206a409c0968bf69cc3085410d82f09c9355740888133213938f677c8ee31e6a3cc478380d31c3103a603580e9031e38f41ac86ab25ee1a544eb96b5017138f63558087100e0c4c34a82f108e60714b9e4e339c66035406e8f309c673c5c06c91448b7f16fc7bf80cd1e2d38ae7158e3301b2034c76f4e339e3a03347c34e2b81aa03740678eea80d738ac0354e31944e26c2715c07f11f101ae035817480cb47cc03291ee9c4f45148a590731c330eb43284c959fa6147c7ed4b2f82f63e9a562c0371f023e1c7ae8f8d0266011caae820b075a515255ac13702563faa52fc2a511f128ae02680e101110e1e5138a2080d754d41c38a2b02de025c52f87b30186297c1c380030c6e0d3c1ab806b192a1b8c70f8e1914ff387c5628b2f1efe41cc8a2914b008a2ad407c84270e8e4bac0ff8a7f225d386670c80aa9c3f54aca948fa09c3338442d285a30c8661e432890729c23452cc3c90349bb7164cc0e4c958c6e01ac1c386ab0e4a4b1cb1388f92d6211cc6d988c4965f19147d0851f1f491ece18a816f0c6e358ca8596a308961ecc2084ac5a06240b428f9006945705bc04b8a5f070e000c28c9883097a12fca858a2b0112032c07580e1069e190c547d8791059297e35582f125ee1a54171847303960df459788f8900f0c4c97b40799ebe3dc403c8f688c8b05ec8504643a00e376c7a845bf81aa033c77145b7958a28821c3d4950d2a11b40ba816f29c6025c5158387010223e21c3c44f11c606fc1c04275a1f644048798ffb21fe4184788804903fa03e4a6141958322065404440c38c6e030c2db82752ad640849b2874b0d120e1a248c3c30981077632285bf0c85030e0ee80c30c6e0c542db83c30922112c260819702ea297c40344918b6e4084ab58315043e1aac23987530922065c0c98e108923538c4a08c9483bb18dc13a416d996218ac0b68032818718dc2db83c30d56230c2de85bb04ea051c06184730d2a112ca7184c10ac206fc0cb81dc818716dc1e188c30b7618bc2de86ab151e1d4c2af94e309221a3c061971902e509d635592f705e21a5413a4e11843e1aaca4a847313ae55ac810837d2a861e642bf80be992b1aac239817506fa1a24708806d192938461de87992d6a5ef4b9180b88d1b0b8c172892d12960dba0eec6910d0e1a3431781dd11c605b6b52971902d90b6e35582db25c216ea3fac7f5125937b64c496a5165f01b449644918d121a3c2de85bb06fa18bc0ee96a512590ac617f96b283bb18bcbde40c38d120ef4bde892d06ce0df4a1585888007000c15884910c6e030c1e1956b028e37b4c538dfa818718dc154800309220ac406186ab0b6e140c283872506b205ac0ee84710d2a1a1ca7195c51c2216cc6628b2e9c2318dc154800309220ac406185b70a0e140c355872506b205ac0ee84710d2a538c22786912a5a1b8c2b081bf0f2e501403988e3127718c4b8c47978dc618acb8c893a83bb1b8c10f8e49077a1d4c951976329c632c4315855f06fa5c6449640c38186112c0ee81750b6e14fc1e1957683bb1134228844f013e5f54319834f06b205acbd78a3716020a72061c21f0d5637741e1956b2042051c3178ded0982629c0ee87970e4a0d3c1ac808925c25fd40b580c305ca05826f6c5030a7e05d26eec21f0b6e52b42818507077a1d4c95187252ec6538c658862b062a0d3c1be892d01861e626c3c55f0c2935ce0999599062126c67a68ff902f63f82158d4590922000c355863725ee0bc434786890d261a5410c82b10a06141c27e89b1078616f42dd87250ac218acbcc816b028a064c2bf49b18c6e000c17892f70d2a0ac427e82192a96516424894ad2ac200940158d73032626c26b9c3bd0112063c4d844918006124410f82a90d5618dc40385030a0e1c943718315069e35cc1e1956b2042118c22e84c1106615fc36087a325c2121407082ef05c65d2cb0f856e9ae7124431b82a90006201c2838503062a) (ReplayFast.packedGroup 6 0x4edc17882e305b605ac0e5837d0e4a0bc41718e610396159c31b868f276e0d9416a806d127624b21b2c6890d1e1aac53f42db8d1e03ac131951f05aa159c4c486330e49026610587008117048c17288b8801729045164005804a141c281863700160efc20b8dfb0c6e0094281800b077e10ec03f86ab08ba37846e4816b000a141c9db92f72a960bc4171808b0b7635ec392809907265d2a045c0030c6e1aac012850308ba002c6e48005077e10ec073954b2732022c8038fe902f63d42045c00505e218dc00180250a06141c355845d001637246bd95c51bc20efc21d80e70196552c9cc8da7006a118c70881290eba2284392851501162cbc85690a321160ea470b408b8c6e1aac012850308ba002c6f083bf0876032c2838dc9000a13f443382f1000635ecae28c490012452a005c003004a001400582db01160d9427e94592a96030c1a991e886cb0d3c8f442db86ca0d641b283150116002c012846308ba141c281863702d602742db83c32ad6408416d84908b6f002c045816b06ca0c541898005004a118c27e85070a0618dc1a787250b6e02046fd44b38d5601dc08481ad096516de4b388c70fc20274a0894dd03b65e0c0b085dd04722de403b43e1a00e44bc8a581ff1c4d0d96045800b009a009427e94592a960bc4061818f03260d941e1821901110d96002802509fa002c04594592a96030c66c8c49027a064c0c78187009a118c2838503000618dc1a982ef0e4a0d94044839b07c2295477c43e1800a00940018651215a002484e4365810e21fa177c0d91e5d030ebd7816a8117002c012846308ba141c28186372a6a0384a2981c101160c54ab589670e4a070446387e48117025402693b725ee0bc4496826904c21a3c026808a80170014012800301860f8418982ef06b23e8407a914502d6002c1b242ef85de3e821f0cfa12a960f840b2813d21fe16760be90a487c345149cc836582f64292177c16902ce2fdc8a240c3800a0094231845d0a0e140c31b80c306260c541f083c32ad6408441984910d8a1d5cbde8089032603d405982db8d8a0c4c41987572f7a1aac39286e305b61fd4177836487c30f840618313000a0094231845d09fa141c28180030c6e0d641a7872502d603d400585b70736190c7198e110ec21d443ea88c930f219142108e191f523e7c2ce837891933c5c8a18dcb1efd16de18a831309825ae404496b50d86008c0b0803d117a4c040e543e1818600940b38169062a0014283850300060f8425c9497069e16da1f0c6371bf5030e01285070a0618dc17880c3031e064c1f082190f2f0f0c2bf872487c3030c31b8003004a00143cb813d07c2036466c8c49031e118c283850306a61c9443f839b11922956813902b19ee3fa2464c651214121fe012850310bf5b2426040c38c6e000c01280050f2e4bdc344868f05e24edca2c84fd0a0e140c355835d02d6030c1e182190b7a1c942b087112f31030e0018637004a00143cb8e332a964e646d382f108c6141c28188c91af6030cae28e49025261e46248761084e295470c4797a8b2141c281816902ce0d743d58d7b1b2a0d22002c0250a0618dcb36835700091d5e35585d50bc20bbc2b747419bb602aa166c029005a0582057c6312f3102662de85bb0ac21e5a002d2f705c61a2434782f12a964edca2c8e61004a13f4355863706b60d4404c816b2f5e0012045c9352d220dba002c35b0c6e1aac0128e61276e0bc497b868f0d120b8c1a8809902d6552ca2c846309fa141c2818005059a072c0578b7901161754b5187150e4902be04092b50eae347a045c2c703da0d6c7158351181e0d6c71583510c6e00dc09481110ec21d743a8874130f2058404588990e4a3ef443f8421015d1d068b78cbb113a1d02002c35b0c6e1aac0128e61276e0bc497b868f0d120b8c1a8809902d6516427e85070a06002c00283c3256a347c2de87578c561584bcc400b809e0504a8584b9011100161ad86370d56009473093b705e24bdc347868905c60d4404c8e2b02d6552ca2c846309fa141c2818725181e0d6c71583510c6e04a43ab8ac510be0b54122800500163eba094c133026204a483a4c0f9bc6019242fc161014618cc153885f1f551d5e3ab889982f622648574757808a04443ad87570eba00dc8b787411cca07b444ecc0f1139399613b956302c13026b5a81608133118c283850302ce098ca8f8cc12a6a03ac16a809b013230241e192b51a3e1584c084c0996f2175415392db2866302429e4e11aaba044409890729b4f3c5c783817b1dc536562db8713070d33de096800e8b0f16942ce85971b19002e09b81110ec21d4400580ad011a3f547e38f6b0416369a005cf471e8a161c7854005826204443b0875110fe001405680b12ce6002c046841f1f961d1c1058fac97ef05e487f40c3a05a40d477c9027018640aa568c037075a194470b908a951f014404448c99c6645148a1916f227e401c97f88c91e2d29fe3199798919304cc00745878416161a43fc87f1de23b747388ee490ff05ec78687131e111ece3ab954084b309640bc81771e9509667f1817d1e9d030e09b820b0752003a032d01122de40247f18ef5202e403c0968e64804b030c03294cd004a525443f86951cea05d2012c637004a0efc12c81972e29096601280650c6e05d405b9566804b01940e080c3299a)) (q (ReplayFast.packedGroup 6 0x6a41738c2110cf2cbc855482d86e200041dd86e32e7a157c6f347f588ce117c2318003028603ac1528a5909471b0c1b880010dc605bc08488b90e260ca42518db32d6e0f842b5414388c623e2002c71b000a0aa41b8800108ce117c23186370e2e050c3a987f5016e55cc0b7972309ba0d740a3821f0f2d1376371871306861c341f084dd2f311fd600186e306e2000431b87170286361c22f863113120a94c368767000a0aa41ae8d7b0e2615ca0a1c00505520eec00181430412080497692ff225a051cb0a80b711bd050e00282a906e2000423383bb08be118c0018143016e05bcaca846106ba051c42f44618dc60d0c38698c6828718dcb16800508c654d447c83710002119c22f8463000601fc15281430d8622e42428db307c250e42b543e18dc617542ed871509ba0d0c0b781093029050e15286c306d2128c38991630c76050a1b4c0df1b090016001863708c21c6c1dd962d000a0da43a9912104065d3489f436980c207dc1f092ff0fea01440a380b7011100160fb837100020eec23186e301d60d5c0b680052b2a05bc4a0889d00de025c160825f04ce224cafb85f106d200ca3fac06122960f84b0a92ea88c31c6c23047e1843a15fa16dc651201107e60fc8fe3143a0b6a0fcc12d0ca2400c0fc900488c3118400186372c5a1f848039073228a1944213841f17911f8631b83710002119c1dd84630dc603ac0b687e088c3118438d86370196559c001816d04ea45120b6c3710002119c1dd845f08c61b8c95a8351043a1b0431592e102de23e43d185bd0212097c133837d149e05b42018a1688c31c6c23047e5a0f64044894897f226d118631b80cb2ace000c3f2900708c245123f2c3bb01960dc4000846708c61b8c3f0c8f90fab098c12f82670ad65abc31885f08f67082410082070c8a467a1bcc045011a00d43a283790e9e0aac05645d98c8a17620a1c143073e45f23d5d71900651d5e2a886968c8b07dcb0e8c488bb3080c105919c8b6f0e949ce4567a00e18ec80b44b38836050c31d8e2688c309d47134429941205821eec0390aaa0ea4b1743798f662252177d16f0ca241ea12cc04b009242520dac3a5026e037412c82ed1ba606d47f28e9f20bd06d62aa89ab03690bb602480451ec106d63a187870369096606e865104b1003e00782d584ca45541029122801f106c8b7800f00be0b54176400f883645bc0a1806502521764328800f20f10bb678a912701b2003a16ac0d9085210947908f1b0aaa33ba13ac429084a2f22045c41b22de41fc045908284cb080c105912c818754ec10a980b2d9d02be02382d4811741bc8389079033615541ee81b52b2e0de2012c025207a081480c40258406082c80f40098406082c844817b1f2900160fb8a8f1139000e00180250a0e140c31b82ed0e4a000c057802509fa00145dd80c2800b009428182650a0e18dc0b380af05660d3c18a80030b6e1a1c342808a800702bc00280250a061aac31b82e50006039c53583ff08e21a1ca4183530d56001431b80250a0602bc13282e50006039c535847109fa0ffc34394831b6a141c230400384ca001401280030c6e12cc0c3816902ca0d4c1ac92f705e21a54a56875319b2312413a8009205a476c07d8a0f2b350026132800500060bbc004902f1df23fa48139035006a011c0978098801309946248005000639bc3ae8009075604d43288ad1215900261328005004a000c8ee800923ed12ce0578265000a009427e85070a06000c31b846102ce38cc0618313069e12cc34486870e161b04a7194ad0fc21d4c1f0870130f240a2259c0c306260274371804d0966233a061d4592a96030a230c04d02d6038404a953503820acc18a808908c21a2434394e3295a042c0dd85668b6f18dc01285030a0e0994057816b056654d4002846183820254026966303b651943f0840903d6231c4718ddc856735ecb3140f5856643f2057c0af01ea0bb61ac813c85cb141ca4240f5804a02bc0b2816904ca001428180030d5618dc1a9835925ee0bc434a94ad1b921d4c66c8c4901ea09d41598e191ea10ace0be90a081eb01847398e3c815f00942818637015e105c00286ab056611c4a96844b024200943558005056611c404f869504ca000c97b834f01ea19147b18b2f0e263e72159c637004a140c05784172c5a0acc99e816a856718dc0128503015e099400284fd0a0e000c39280f505660d3cbf442b3ac5a05ac1788753056503d69719140815f0014057952d0d5611c4225869525ee0c54090800304ca387c1a7882d05ca378cc3c86450a423e8a057c0250a0e140c31b87250dc616dc0b5826501ea0dc4000802508c213f428386ab0eae0d74ab88315021e104438580af0d2d0b963228fa0815f03d4371837100021aac31b868905ca0b84176816104d65ad41bf8615015d1d5e2db816b004a13f4355870d0e261c441a180a508291c068f8852123e9190e6e681608b6f0094230800304ca141c281863702ce1c941b880010b6e0c541a78d9501171aac0458af68b6f1eac6ca426586ae09922b3c37b00650d962ee823904622de212cc25913610b6e32884b505ab01147ae426586b618dc01285030a0e00149db8e6125ee0bc41718695295a0b6c27e945902d61aac16a82650d121a3c31b80af0e490b56002802509fa516473092f70d2a52b431b85030a0e) (q (ReplayFast.packedGroup 6 0x301c25a8e0e80cb0194004c89900123eaa032c82d1132378c0da811100f21d82007c63706d612141658409001e0e1cb458ba90ade245c43f400fae6a003c032914f04ca0bba1b5c63706d60f0c95a83870b122ea42b7826f11890daeb9a800f118e01941b582ee919f0d5471586970212013404e84092f5e0b9c2038a669193012c71141b59bc6011c0bd80f9036a3f12450cde302f603e44678fc48eff14bc28a88a0825304a47f1812d20111c2687e817721410e1e1e185bd2e4e020c1654025804a1c2438d83868bb32dac7ef44a38b322bfa012c71b00490f861b880012d5e50d21eec7b30bb10a2606d8e32811738cc06f80d71e3900961f080050c6e1c243d185b30fc21f9428384fd08c60d7436988c907ba0d7431b87a30b66009412282c125ae5cac2514025905a0d7431b87a30b661b8c30a8899249e03743bf809d2e5609bc144946526d61a140b0969101ee0964045893b004a04443ae8775031a1084906957924c924ee06e874720b91dfe06e882d2f263f2c778800914dd0f761ae83dd0efe5e7c160972b08290f763d184610b0e1d04416835d0dc618dc30a818b0c62520cb648685054a21fcb8c936b058a058401680f703e2233c5c9840504b21d1c8258421203a0f7482848cf8e82062c2c382ed0369232600791628feb00dc01c80351ded1f9600281748fc300140b547d58faa49d2384c7170e111f5628f92788e131c3438883e1000a1b8c001863706a20d0c13587088f2f00041358dbf1d023a2c4fa8e588e1305d40b584fd08ca1854bcc854d0b6615ae6038ed687c31c6c31b87970ad6118c1f0456b8f461a9cb9a856f2b0a1754a3d43e18c6e1e5c3d186a707c215acb9a8473089656122b5c6370f461a9c2a586e32ad25b2438488a1251a5614656856a87c31e8c353854b0d121a54b6483e12b0a15aa3cbc00500061c3437183430c1f1a9c2a581752b021a9c2a5817502d613f408484288b3700142cac46302e9100e10b831685970ed49ee41b58e8211846f181890e8d001600281b505671c6c001851504eb051c26081f9810e0c5a002c1b50e261f840b3835d05960012045c39f0c1d001613a8083010a06d4389870b000a1f840b3845f06ba1f7c387871b0dc6000c31b8595048a098c12f82670582253c36985f109b6100c04581f3285a1a9c159408b82ce18dc2c492b52e6a022c0fc846116a623241cf8fce811745bc045459586ba059c4a044618b36168c2ca8d8c84eb06d438987e106ba059c13a82cb919e598a13ac6370e3606d438987d50fc20d74075800502ce117c3ef870f0e2e1b8c49d87f5048a098c12f82670596253c2f889670f2e136c46392d713020e6c04581f9ae6a118441682ed302a03dc6f181110e8e1d742c3877516a606347ea851f1fb9022eb9a816700060dac3f2808b04ea07e24c0d6b930291fd631b87f4927706d438987e106ba059c467c2c1128123265a98fd49173598c29e47e1836a1c4c3f0835c913b480c86182ff238522566268c6718c231942758ca08feb145443f47e19c3a06d4389853c856703ac1598029016a5cec4f28a250fc215b2159d79519822ea20dac005036a059c6de82b3069e520a159c005036a059c6de82b32905117e3408dc0856718dc15980ed2acd0ace31b871b0e2e0d44159845f23023f4c0bd90d888bf06d40b380050686217c23986a70c6e1c6c38b835105661c446de94652a52105420885db076a117c41688670c7622542de8cc500fe55cc47c445f8d4e18dc22f87f50b7a6104ac1489596d63d6c64a958c90bf11442269814836b1c6c0da834f070d1f561df885e870f000c0a38317010e217a1b5c6370b6609942c39154836b1c6c38b80050dc6000c31b816f08ca11746f081b506d60d746bd82b30e221c341a184150bce55cc34b95c52d6e03dc55b846704c220b41769793144e0e1c71887d5040e0e943a3489382161f9a1b5c1b50c6e05bc232871b08ba37841a882c10f46598c318841508225b241b58980836b18dc0b784650e3611746f080050dc6000ca9a889306ba1c4438684150bb6179c4c4869700fe0a94a1c81df20361fd43b38a1f18925e4c5138261036a1f52449d5352f2a026ca3b487f93ca289426047f58c6e109c43f845f0b761fd42d9487f87860efc213845e84c344740bb90d8837309a413081b911ca17c23fac6a72b7112ceb0a809305f5117e259845e85db011c17647d59ef205ec83345b7834e00ca259d16f25fe12cc17745678c62105420883cd0731137606e83ad2739128e5b58f9b1eb63dc44bf8f9485b700ec06e85b684b3011c12c41f983f20b6a233c0db1c3d118606e80cf03161d047ea445f8ace4042213c3691c3d001638d800482db05dc88b414381b6393a002c4670776117c2318003000a050c42f800308c6117c1dd8467000a18dc0a180b706e20004371814706ba05b43ea414382de0dc400083510e22137423086a92d5d001631b962d000a54d43fa8143054a5c94b64800300fe0dc4000846708be0a9445c94390776118c31b8713094611841a785bd0332069c416855310fe0bb4552842714863d2a213c0db138212d42139549235921febc9817b1f320ac47ac482d82622ad23fad5350c6e00141b8800108ce0eec22f86e30fea20b403f806d01d602cc15287670b7a1b0c45c862b06fa157c6ca81090066) (ReplayFast.packedGroup 6 0x31066b4983b1ad9308600083a9073a3b12607c58f2745302600b8c5c97fb0134029841083c7328c5b681e3189d2fde3138cb697b320e49a14bbb8a4a1cec4c74bab8c6608ec2cd82a6975312e425d96b4972717dc9c04b6ba31243840bd8fda81eb03d47ce4b41802e2caa597c94b2d312ade47297ac92eb22444ba8ab69637394c71b81791be12bfe102820b18920bec8ca4a6f81b229ba513cfb722bd28863518a20801704c400548918296289a420c4eb108117ee2fd88908b3b16746e34af7889e62921b4c0db06d11b4e29d86d2908b0f34422424d8a9609323c1c0390f052b8e30c8d9292ab1b144aa49518d8a2542568d8771e11191689f8133200d17ae02580451f9917862f085eb083108860d281a104410f7632283dc958b09e4794485590aa145a50bceff2dde3d6221bc437142d2ad600b8c4c90174c3c40586a0954b04dc09590b4951f4934be091ec94ff17542ee829e94cf46348a4863b2301037653380dd01b647c2533d14901be460252cc1c30569295606e80cf1fa5293e06d80cf1f4d28b6819905d0c764152510c9532a690bae0af851683535adc17581a904d9287e19483488b6f014cb5483930b6d2876ad4864094331dfc0e84a17acd633fa507d61b0ada02e4014825894130f0c95a49b18bb246324a6c94d0141219e91583df1e7d16fe433914888cf119c2df49ab925a538a4c1cdb32d5e104a4c0c2b5037a0d9249dc6a70c225e6248bc4ef09d22dc2467cb7d16d213b45a748c9834a07b22c8c5911bb1119e06d8e20884f119c21348c7a2223ef40be90c29143224c4dd84e913f522662748ae2912b55cc2094893934a286c27689de90ff2884435c86b02f205dc7b1486b9efe05f4839431f863e47aa416c61907d51f9611c89248fc3025c05c47b3a196472417f92088eff4bdc43582f08ef71a4c34888928eef24b497b47578d661ad43588c408e234bdc178869306d506ee0dd80328daf011c464445988b217221eec3dd0f66465410291e08dab021cac1460fa5e6390c5398df6863f0c7c7e0459dac6a39aa2cdc20f143d09ce2eb85e904e5165612f82670be115be2eb85e904e114fe2ed949e89671754c13436591c60d9221bc5990b2633ea094c82d02510e663d186333085002636a86650dad00160028359001200141a996c886cb1a9cc51803285df5ae460442b58d4e5642159c63305410a26472841280130e6400281450a7e0a9438b835306b655dca1783bb010e5aec1598491051212940018631065e0ad40b4800905de5cd4b0a8365053d0bbe0e882ef23d210dc50c855880130eec04382a5094a5a14064802903925cd400442b586b60d4c19787170dc6117c71480c927ea36f43ef80032a6a05ccbd7802d021207c43538c4905de227415a8baa873300140a2853f06a60d6c159849105121c5cabb942f07760ed404396bb094a000c318832f082623142f793f1054607cc004c00905df0bbc055842117a10026624889d00110ace00281450a7e124425280030566038c1ad83532aee5aec04383bb285e0e640b4826b096609640ed96828733000c071832f01262b3c37187df1c5236f40649701046210341cc81e70596493a1ccc1e705df0bbc5e9842117f10bbe2b78bcd070e3282159c32f0c622b3c00281450a7e12441448187094a000c15295772d760d6c1a9801b010e0ed41dd942f0e0a104c462809303e655cc13881ad02c60e6444e82ef174a22542948823255a0acc052859904ba519a1ccc399182a2fb45e98bf9014e2f7a1ccc3990ade2f445898bcd17961a6cbac456f884202ac201cbe327c62f621cccba1084202ac62593e318790e1e5e98bc709d62f221b5c2692dd90bbe87f859d1f410b2e31b877b0b322ff2144c00506a65b24a5840098512002415942b585122e9444a85990567415cb599210851340b43bb91da84cb1a8c23940c38066238c1b740058186229c002425d89d613bc6744259ada25b3a061c0050e36358c06187110c6e0964232845d292e0c7425c85e72b46260a12cd68702dd030e15a8004814b2d04bc68d8e8013002415585590b322a52004cb1b0b322c7a002c003001200140a38402800b18dc00186e3000a002405287130e1616543f2846508ba05ac1ae953b042a030c34b81092ab60f0c2b085bb034650e4658825d1209029605287a30b36002400287e102ea0d7423286370006096410a96cf02ea00a4016948b09fa058212cc3c32709029638d80a4836b00dc01d80351df5029638687110b36002400286e3000618dc3f284fd08ca11741a1834502d6183c05281b504b20f0c66142598dc6069c03f9411082906d61df95672b4601fc66281a7ad9e556c3ab408b8d46377a03cc3bf1bdd00961088a1e80130024159802480cb0a240454009804a18dc3bf8008801f05ec7de4009804a1c3c38587130a5e001431b817508ca118c1ae800907864ad41c38ba90ade177400784850afa5e9443f400f82ea118c232856f0bb62ea431b858904de104a004c00302d605d4232845d08c60d7437184fd119e003c283973500ca0ed4b1a848505961a5c084808308120024b9a817509fa05ac00180792f4e069c02983930066056c2144079905a0e640158161251e0bb445088991bc63dac7b883ad09690196416835d0dc618dc46380652e56101c160828d0c2a0964b478b91275a)))) (q (q (ReplayFast.packedGroup 6 0x11c26ecc58b148d374e0e981da9b9b481c86482ff238d219e43392329b972394061474181561d04b1f416d82da45a26e4c03728aa5d426dac3b72d16281a48fc91f09c5369ea2093589b27085c0e44d919f82431c0be91149b1b152c3538108941f1a9c50748d5a22643140be8fbe8b63081c46a406781ae081c03345af8b6216bc044406784a6124c0334cf581f6391a624d7512a26019a57fcc4915fe47ea2f1c5db0bc6198a660cfc3222e05f48644c6b9b6a47e2540c3bd140d290e06b80d11dd104d609781351fdd26f67eb8179223d2616baf8d848cff33d488b416d8cfe05b2473c2c92e5505b60b69064913317742f2866290bb330413180292e7519fe0bb90c88cb303ac2ca89888b6b290c7ac41bb9d7a06ec54096270b6a4d620ddc1bb02dd0f2e11a92b685d73c7c4de8eee840b3f0c864817b22d106ee175820502b622f40dd94951b22364a175c205079605d4175936d28a2598c0ad846d2e365e5420888990e490f2e0ba8205016e4db4a2894112af611b410281570e4a08d4373881b0c1a256c32c81bd08662612102c16f040a1aac6d34205840a19fc1e582eb0bd6217491d467f83760f2c39282cd0b920b3c6d3867f0d4e31acb9181cd010e52420a1c20702850f2ea4382eb87960bac473851687970f2c3518da692ff54d40ba43cb8796215244ac65706b90f2e0ba83cb0a2d21765fc8be309da0e1a32cc627059e22643e7885d112917ae5fc8bb706722a321e5c72505d6369c353846d09b617ac31383cb0dca02dc6c6975f1b661c122f5c51707fa136c3728097040a17acabd971b0cb25d7c1b583fd07ee0bac32d858107fe4d6c1228dc906925844a01913320ee44944bf900c9b930d24bf589c11bc537060978dc0912b5c8c44a4dc1827641d26dfc137025642ca102c20502dd196632c82cf1af536d68fa851d2291358e12789819f26421c0bd912a840b260410288af179a05d2102c2050a2d22666d9822d251917062e08899158526061028d63130217ac0ba4981840a26046b1c517115d260610285170c96196c3068db502ae056c97783f51302358a6dac2cf0c9636d46354d6388da36546b14db58d4e369e42f846e9b2b0ee4b574d6388da36cc6564c6b8c1a17241f4846c94a718d45294947928e570a61bc08118d5081610284de89b361b447c4205986e22bc26c820526b21c9261bc175040a17aa04cc13b01312f3607687e08ff704b483e47e593ca55fa3e5c1d329651bae0bd90e28bd758b42364205924e08121afc23b06825bda19fc3b907660dba193cc8d1a1e005c61b4205864e08144a0432789be08141e78627064e0cfc1af83ca864f0c9c102835f0bd60d3c928924b0a42459a2f5c34906b913ce34d9502864f189c1e7820506be0c9c1e5833f8c4e0f3c3728609067e1f942f84327840a56bc1af8d630bd61c7cb728627029613cc304822d0cc64f1c2c58703110a220c40c8d8b064d17ae2778bb106722a1a193c5eb0cd60c9c5e045eb97be4b7c60a44f386be189c1e783ca864f4ae4c488326879705d423695351b66104a1afc43911f10c8e35795ab0d9d0b7634e86ce840b0b3c9f982052b5e091422686370dca0f3c6c684df2ebe088c1198925067e0b748f2915d246a148409c80db245e196c1fb83ff247a17ac10483af263600dc82242dd8c4e1c7c6b1865b07ee0d7c16e84ef08de19e42c0832310e24ef45e54323a51619bc69c42dd82961c7c23786790d3216049e393c50dfe300c44288831032362c19183ca840b4fcc10295af089a1c7c37283cf1b1a137c1198925067e13cc16e8c1889e736341198925067e0f3cad7844d0dca13cc16ec46f2ebe189c33c869908da0dc46d98175015202dc382841b0cb6160416e8bcb0dd64f9a16ec19d28ce0b74375c8790e7a0f9a279cd8d0466249419f86e5079e5d7c226846f0c4e1c7c33c846d06e236cc0ba80a9016e1c1420d865b0b024f1c9e286ff110e222439e873b07ce148c66f84a71a1d0fa6ae796310cc50f2e64d83eb30be333a102d5af0e3e137c6c68233124a0cfc102835f983213bc5ea433f8d4e0df4a1f42059b1a08cc492835f0dca136cbaf8627029656bc2618d870cf21a6423683711b6608140ba84ef0dd602dc5e587050cb6160419f934317990cfe44388310aae0b765e8858f1799081634c86790446189c122871f06e236cc0ba80a9016e1c1420d865b0b024f1c9e286ff110e220c418873d1b16300c19f87cb0ff613cc2ff855707d215741e5820505ba0fac2c78cce85bb0c9c49782dc9b0f113423744b18c3612c426948af915e361a6c9d4950b6b113c23685b511f1361e6c391889b0b192c6c24d639ac6147428f922c9b1f08cc0194d87a4e2148493b44df889a215426f48af9b0e22bc8c24d8d8dca4dd26c3c51d0a3e49b26c2c6551af703b44c44d77a7da20544c74d63a2b6146c8ac41bba92a05bc34a8451089e05d4a718097037530266048cb2969b192c5a64d1f8c1a4d2a67bc51f24ad33be6408017185532ae6bb8cab002e315a604cc091b1131666c18caf002e3162562cac51dd133667bb827921e933161288a86969b19542f8485dae5a067c42e47ab859a172408087aa922f245c5a684eb16b1330e8318f7502f643a265dc3c3077e198a65bcc1109d62fa2656c6270831325606d80d51e65312610482072435) (q (ReplayFast.packedGroup 6 0x20cc1ce879713e239cc2ac805507520bd425185550c6e36ec6fc82bf02621e746bf963a80ab39cc7348e0f1baa080402a81312aa228c20d3c1e500f2140c00083710d0a1a44349868b0a9619f410192f707ba0bcc41981a705f60914942808702ce02d43f3877b0f1a03dc5658c211c96085c31b8e70842f30843c6800106e21c94b1580051c9a28ec307420383ca01e428186850bbe175c0b382f31066085c94280b5016e1dec3c6801d1976080a179c16703ca177c2f485d704da0bcc33180ed017254d4013878d27321642179c5e90bae09b403c85df0bce0bccb2b83b32a6a1062179c5e90bae09b403c8dc684071c941a7871483cb01e4273854b0a9a16cc00882030e3e1a4c2a8854b0bd2175c138844129c615342d98637000200ec0f28dc31c861c641798e511d0e3b244fb891b1bfe0e94b1d42038a96153410182190b720f0c3c642038bd2175c13680790022371a0f2c54b0a9a5ab41db964c80f3228403c81e514024edc3308351180e3aca0f2c07906b601e4450882500020dc45c88b9b276e0d44101816b1c8207946ff878d2c6a5a8c6f48de51bfa29bc25a8c0711ce378a101cb9b276e00041b88b9102ce1e34b1a8de90406301c994854f0282122409088a7804e5e522a7c6910d26042c2a785908407395474d8e691c1e38e40f28dff04063722450c35700f12096b98878c8e67051c00c44a38a9615342ac880509462bf22b7c5e90bae09c4000803b06e2152c3cb8e4313e239cc2ac931b0096398a1cec5e90bae09b400083710a9638ea03cc5070f1a58d4281800106e21a142ef86910bd21a4c345854b0bae15342a8867d00f205144bc816502d209c42b78cbb1aae0d5470d88f72a72038c1ff81cf0112198c1ce958903ee0d4c7018e2f1d1e16760998dc88adf17a42eb816904e2061c25284e70d26152c2a685b31066538c3cb89f10bd639cc2928825103a301c5498a87078e2a4203cc78d0a061ccc03c8d570b3a20cc2b780b5124120ce349854b0aa239740e7459d8f1a58d428180791aae386c1aa85d70bbe1ccc3318cbb0c6e3084000803b0bd2152c136859d02d639043cb84d71bea27c473987192636145c0fb8439097602222cec16707fe164203cc78d0e66140c71e80791cb615bc05a8167114e1dea03cc5030f1a1c9471e814700f21ccc2f4854b0bae09b42ce816b0f2e2284739854b0ab2135c0a58725000a2c14563948915bd16763c68503106617a42eb826d0b3a1e32419c3bf2c551cce3c696350a06000401d854b0a9a0f0c2d988332d5a355c0fb86d506aa04b470d847700220e7439984b50fb63824b758e069c7b38f43924dc7aa6a371a72ece5b25ed29be0008ecd14de3752450c00106e2152c2a68ea11cda3a9c21b8cfc9127224c450939b09de268a6e1c69325ee59e400083711d0239746e18ea1198939d6000854b1dae37444fa8e669cdb000472e85551d4d37f66fe820b03fe39b26fece9b03fa39f2490c1670ef5246e2a5854d125e246ca8e89209477000401d81e51bfe28ec98d8dfc9ce7093c1298dba8b3b54d42ce439d80020e741d28ebe9beb04c40958df49ce3000401d8e511d0e37fcb1d4e5789fa145a6ffc131026e37fa6f4cde91cae392a71dce3b28ba5c142ac4e45809e01342c84e4184e600042a58e4493e300042a58dc31cba27c47534db983ca390406b8db89cdf12540914e5b80020dc42eb8551042e2de2726c1e51c9a037c7204e439c86575c1008e5a9bd3012c0228de89c8b38ec7228db913ea3952721d5d71cfd096e31a825a9c2b01cc036843a90b31a6c42c4d578bbe175c6ab4e1380e601c4419412d9c2a390c0968e129c2b04ac09b8e149cd711349f48d869ccb4a2c41742dda81e0b7272ccce31cb11ec610581fd0406464a15ec207057a1ec41874e61826e39826abc4891aad2cc6471846e8a7f0e9498d4249896609ac29f824903992cae5988b27094e2caa730c12d027641f272cd3610a2d1c2638491409aaf32ec6ab4cc3998639647c0817d20e939660bc81771ec9393e1f98b4c9c93453417f913296a73f145a9916a83f302140fc4e47a2ae42e40bb910a9c7b1c4c1ae4dc19f6a42e40be910a864f0c9c6894dbf897605223fdcdc11b7e1fec8a84741886e10843a04e37896614fc2094e33872e2bb2638c6b518e138a68fe90b905fe46f2713c49f1b6611aa6f3cb9d1bce2d1a3b3c6af0d761d9a6dac695093d31c63588c708cf71e34238867b2d4922ce45992369483037c71047678d6e31b21d3ca41074e49bc1d4925e8afb36d42be876694830eac713400b801629047144dc182723702597c6c5165d38c691191fd0d9648a2714d151026604dc8094e27874a0eb493143a7874e0ebc9304037806e00ec8284e2381562fec5d28017176d184e94286129703164c2cc8b809c430eac9844613846a184c259853f0be120ee210883a916748c4290915e8e6b4b7c45988630b861cd270fc4a7194138762c983c692df1abc34d896e8ca71a743294cad809a014c65644b1887e12c270cc5470c421faa6f8c6b90d7637c22c1c1ed0b05385e564801715393846052978e9bef1a6c3664df18d5e311255acab51aa937be5d680171829379e5998017173130a666e801718510c8619097b09bc35ed417e84789bbf4c0c48987ee8fe31fc431e4ddd902a21eca864ddb86fa) (ReplayFast.packedGroup 6 0x284cc508b870c82088c3a48a948b0b21545f5880f0b0a1efc3db881510fa054c28685c32b961332407c8552501161642a8beb02a61614a828c168b0b161419c8a9510aa2fac0f3871908a617dc1cc8b1f29de331c335888a87331b8c1a2801b04620b04206839904d9161642a8beb17ba203c0a98c170b0a31c263fc719182d161642a8beb015613ac2c28c6f90e24d7c966832097bb21545f5871b101e305a42ac855255202aa42acc6f182a079c494851917a213bc30193f309fa144c2878c170e4a21545ee89a10fbe052c35c8bbf04461c0ca5188830cd65d9a638c71908a531be27f81e7251131668b88fc902f64332627c13701b61d52614d163001f003c86147c182a64e9c3e088d0933b18d44ce4c07b14e0e025d4c507285118fe103820b0c7d03a639080e88bd3432c0be8fc481d3141c07440758bd201d24a9c0bf0511182e3e093a681d31a8c37d860b180e121425c8a2102e203a44a94a218d461bec3058a21175130869a094ff186e281a4a9c6a312a61bec2ea85db082654d40b94c078d4652325e2d1411f3a05e487e4ba9ac56231255bc44b1c4d1ebec4e8eac8ddf42f40bb915e891f2adc247949689931324377478187424e82187c7810f5e0c3a3a1c3ab02761d0a5cdc6272c5904e609c927a972312645c6c6a71b65043e0fb810e9717300c5f284ed17952e1634686092e792e06b3183f50c1e54d246ec21f11b92dde35794d4969b148490940d581aa03347c54b4b85d2055ca0347f18c3a164c3f892d096031aec4e44afd8786230c0444add82f644ea565cd81094e114a364c0ef0ff911fe18186c908fd2b0625f84bd11d52afe19c8a76956f17049cc4ab58d1a05aa43ac87517d929be02793ca94b71704092444188822dda1bbc41906ee103a508c00318b128064c58a01142228ee963871f08a6000c0f34a1194221c7c00b8c89258e17744e98bce9423284425387211463000c5e44a11aa46629c0018bca940330d439098a7185a1c7c61784a72a4630ca4fac71b130927c634d86af2fb5262e4c2898b0e46336a4dcc5030a8526164c2898b0e3e336a4c5c003178926262758dd6930b2f144c28ce100061c6466d498599be337466b8985169653d444192ad265a221440c86af0d3630a463f945906121b4425295af19aa13ac39c94d902965dcc55f4985a9ba30a463f482789d6209a397d73f0e5e2842280c5450b321402400c8150e762004b1b852502ee4e0a4bcc6050ddd256e4ad8805171616645c6495b970a2e045c1494d800629da49dc2371b1d248634d95fc923f0844bc142f7ab8a0bda48dc6030bfa33f248bd21d25862f2a47bc235280e059cc1145a78c1a169a467c14b3115228647297d70065174e11285d2907718143018ac090670e5c9ff93130822176c03e80a0904b385c55847ef8bfe181c2ac45d38a8e18842e946738ce61faa3f3cab5193d00fe1a08635007d00060008e4e8fbf000472c47ab80025f123cec0011bbd196600086588f2f00044c24595800216523c6c0011af51dee0008b4c8e5b000468f46d380023612358c0010f551a5e000894c8d27000449d436b80020daa0dcc0010371091e00082468d2300046f6468d8002262224bc001092d1036000840c87e300041f8468b80025e6218ec00106391a16000895a8cff000499d467d80025c62324c0012fb113c600084f08c1f0004baf45f180021fba2f4c0012d49042600081088bcf0004b4845df80025a522ebc0012a01170600095a08b6f000432445b5800255a2050c0010141169e00092ee8b2300042f8456f80021a5a2b5c5f70b9d1546458939c8a9f52dc848454d81be5e1a2a5c4a308a5053e314814e83970df40e545119f563e5c17f8f668a0b07ec100918e8263183411a81308947359c6278017194510966378da887bf1a6cc298877103221e440e85f71942212c57197912f6a01240fd842507bd12261e485f70db2614c4c594b510f1110634d985310ee206436c86190b26378442543b78d620eda214ca5b07d50f7e09d8e2083572c040d543dd8b6a40521dbc61930690ecea399184874b1abc367439d8cfe45a21aac4e910750bd648f850485e714642e042ef97fa2ada081c1030b4d09ce3578c70849b13b441c930f0cca0f2433693d50995085e099958c818301140604203828e37ea0f2c6b515b9069e2fc872c82871a5434641318dce26e2096d4c10499041e48b88ce80f31a242db4055820e10a201dc13702850046302851080031f7c008803b1c2601c42f4854b0bae15440b4835b06a609c40e58000807700442818e1300a63084027835500de01b403880730bd21a4c2a585d70aa21e3427e803b1c2a1b4c31b805502ce0bbc13892a703960d3c096856e80ab3914008403ba71a0042000c0010a963acc6e28e5f13ea3a72008c01106b600ea008c0790bd2152c2eb805504e2004441987971cea27c2008c5e90bae015413880790d26152c2a8844129c600447438e671ba2069c662405582d200ee02a8079007604c40f28b9b04e639d475141e586ae00ea0d3c0011d920f7c6e841318bbe179c5008e2d2e0d015603c803b02ce015409880eb0f1a54d4bca802705a22ea4bc085908263152c2a8951f104a1a4ca71856a80ab00ec167850300f24a1401d86850bbe51d4392403b800200ec2f4854b0bae07940d382711b72))) (q (ReplayFast.packedGroup 6 0x270a150c4ed0f7e262a12dc7bf13b501c6007804d009e01c429885370a822dac1b48071137e096c4ff84ed1115096e954807186d2003c511807104b638544df8cad09d20f3c4ff425b80a601c4026972914060da45388a23001e014470a89bf0cc2192c32d825b195a0a8452b83cf11e627fc31086a513ba29bc62d84a52e8a15dc51f856908c6475a12dc05300a2196cc35407186d229c4511800f0836008c026804f00e2096c32a86610cb61c7c53a869b137e4f9c277887910e221ec39e935f0e76149c2918187094e277428789ff274e0f243ca970b1336133c0548371079621ac0bc8b7911a6232a1b4c71b0e32096a1aac9f3087e2762139c05300a209ca19ac119128a4f8c4ab431793ce26b452889d127c6292a139c5a930d5096e70a800e83bb23bc52881e112bd07261128e18822b27cc4db883926861c0c356883e817f19b421f870310722612007c1dd17fa013402780bf0392114c08a87130156096c4f9851513b226dc210800f06a9096e029804d105504560ee81150dd21c940e4c0bf022a077438c8a710156014c02681d9136e0f3ca8389f2817f04540ee8bfd017e1ba4392869b0a26145444981c930a621ec39d825b134a277c9f189c684b732c412d89ad1c3e27d212dc42115c6621c4e841c9936627bc9f189d4817f04540ee8bfd04b60cd438c81c9017e132413940bf80da014c1cf80bf00de01b4029807102ca0d743829303062d072638c80bf09ce0cd434d806f00da014c0288023009a01c40398357059e195c32e986b04e613d40a584d706d251649f281d9039221c41e296ff26be133c4f189ff1176279a27ac06d00a60e7a19ac051009a60a2139c69b066a09ca264c719059e02fc2648053009a013c71b81690a791326010801f27710da634d89bf16ee268a12dc11503ba096c5fe43358d361abc3818883255a0cd400b894927ce24fa19ac97d27ce25aa139c99b11e6258c46582d90c0a132212dc34f06a21c64139804d00a6014412d834884e7014c011804d06be0cd4356862504e50cd61b480bf09ce1a6c27a94a30c060cd41708902866b01b40298705066913d6a2c893886d302fc273869b00a2052c26b8329101e23dca2c827312720bf695087391076528a08ac1dd17fa0da408a82fd09ea142453a86af0afe0d3ca2c89308aff01341af8a75017e139c0368053009a076438283c5079e0ccc46789fa8a131c6417eca1b00de01b4038807314c61c9465887130afe294417e8593249d13d64c9871914ea005c4af447980a6013c3448db488570f24573439f8e0a0cca1b4c11514d90bf621089ba83bb0bf40ee87210e46298a0eec2fd109a2ff4285807110aa15c443e80730c6e16ec17e9343110e20741ec85330a5e14b428c98632f6e164c1b4979103ba17e42fa839f13b6589c4e6439f873e013c23c80d308561fb43fb84f50dd6462a1b4c05300a20134154825b06d211e413c872111dd11e6026804f1ee211ec7ec43698e42276a17ecbfd10aa21f49a188851032221c40e83d90d6e15c4299852f0a32014c0288043009a013c0388073124618dc2fb85bb0a12142c470869b30c65edcbda85932f22398436682a906d2096c17e83a111b222343aa889685fb1a6c40c86b70b261b34bda861f0db611e417e847b0eca420a491cbfd10aa21f49a189230a12142c4e18839133d248e5fe885510fa187c49189430a121c8c4f7492397fa142449183c500a601340ec89b29247215443e934311064cb4029804d136607642f789a32c1a052c0a9896b29a6240a43ec71b0e4629a4001893890ab1c8c5fe887d1962215453885090a1627fc4ee89bf27c6222e3908a7490ab222c42a8721121f000c498488b97fa222c229850911c327cc12689b691172ff4297852d00a60144445862d11c21622445c5090a165444441932d120e243c9e4890290fb2914001892290ab1c84531484d8e4229b2407d3410a2d1efe25b8a6e8df355eca468b9108d91af635e86f88bc31abcaee962283bf454c85a8177220d0066a7f83c32682084c362862d2f7a112c0ef81410112006420880c50ae5006622581df028253fc362862d2f7a0f0c9a08213011210e400c94fd0bc21a9c247475996722cec9f18b368e934fb436e83c9044a4caa1bbd28d06ed1a9625393ed09d220449af87b910425e6ca974649900221ea264c3390991161634e800318051286355892d0add067e30682c330e6067c136430195060ce45d641e7a79213b46ee41a7834e2a545e881e709422b3c60a41e7982e1c5c60b871b182a069c54a8301177e21545f581e7125202ac38c83430732114c4a7929f29162c7c2fb82e9029618740ad8bd1006634242109489109a18f4600858b06fa4fc20d3c1a708a631fc0d384530b0a1c7c60a458597a2128642a8beb107212820d3c6370b0a069c39281e7258d069e1808bbf03ce24a40d38649068e1a94be641a7963e0aac30e82250b0a02ac42a8beb034e2f422c2c71b0b0a305c42a8beb0e423054c608b928b0b21545f581e709ce161427592891829161642a8beb26e602aa180c85517d6161460a830117a213a43ac43018b0a30543ac885517d62f441e48585182a1c5c38f8c1708a6108430d87bf06021d2460047bf9026221c6d184ca8e9315142c28c150e2e305c38f84530c3610842fc885517d60f2436e873d103a) (q (ReplayFast.packedGroup 6 0x2f8c1e484d32c1a10f4692989b1a4112c66f8842d0c361bfc441932d17460f2400f84b11879007e274801e8b87189438b85c28c4b1c64312869706c6000c5d946978c4a0d8c64b46258d2e1c6423b832f0d0a189234bc7190e364f8c1978c9d194616ee25394a909de16ea342c69b0c97069c315c00308a5189664c93e1194900bea4b812502465534237846d005e0214a4745c38e360cbc6538ccf19660d8c64d84a727da20443dc949d184910a65a284290b5e170c5a3832f0eb1170e38b85ae8b77212443d45af96922d142148b390d661c0c2d78b43168a1c7c5a385bb0b862cf22ddcb1100061c8c5a144298b762d242148717168d16ee2148b470e3e16ec2148721168d16ee5a18625168a16ec44396228b772d142c985bb1679189659e8b45168611dcbd9858b2c46221c2ddc81d2b9a2cda2b9c62b0dc61b1428a839700324c4c20b88328853189459e85bb168617dc5a2869b0896192c59d84eb0dda21e443b887107b220649459623169214542148573105910a636185150ae610a2325cb370c4a2cf45a285bb168613bc2108ae3132d189631285bb16864aa459d824d166d189638d8b488b7716ec3918b3c8b7716ec38c8b488b772c445a285bb167613ac34d8625167e0d5453d94d910e24a2c16f8d388c4b2d14357869b08ee5af443b887110324a2c9a183eb2f664d042c586cf0612272a2ddcb450b76170e44192ad29522cda2ddd8451a7116be0018b108b4f18b43be425b8056009c05a825a8aff11ec92345778596069a271c26b2ae6058c2714575a49a33dc8b445418a2e12540ec40438086454a29cc0e70d2d14de862871321b914b6bf18675298914a63d3876c80330e5c00c450d992a452406b8f1e8a1317942ee80e7014113d629685370a7214d44dc44c986fa00ca250c4eb0d361cd2007c00f0941126e0078afc88f3003c560445b801e268221ac00f127510c600788a08263003c0984289801e0a22215c00f16610ff6007879c87f3003c6e543f3801e16ba17ac00f05e906ee00781ba8797003c35843af801e1dda1cfc00f1355030e00780c286cb003c1b241b9801e06e20a1c00f0285091e0078246832b003c0ca4385801e10c21b4c00f0ae90d56007874a866b003c42d4317801e1a1213fc00f04fd0bf600783f88543003c22d429b801e24d214ac00f124d09ce007892484b7003c48c41dd801e244a0bfc00f0f31045600789048113003c47f4073801e23c2038c00f11d901be00788ea80a7003c4724051801e238a019c00f0065013e0078088809b392483b4043969a483a011d2530a42493200fc5192c6e133c1e48984801f003c00f40218c362872007c00f00a601341a08051052a4b3a007c07100e60084007824d0006240a007c043004201cc011800f086a045403888e9136613b446b40218042010e0118197001e013402785311121008603981dd0bee003c20d80710c36045435c930f110e207432085cf041222243b780230a32010c026804f003e138446d89a3111e0abca3889f3066a12ac1d7939d02fd007e0078023032e008400f804d009e01bc0b0853112e90776011800f086a4aa44f740738046003c0398435121e298a08ac0730046065c007804d009e14dc298825b16d501460078051009a0d0411d83fd054d01ce390802280df4aa4011406daa0e262a011c023001e01bc436806d00e656bc483407380e2008c03689d90d5e13d44ed869b138e1bf4007841b138613aca2494d50a4e052c0c38517079501b627a807100da286c055807313be224c6cf4073804601bc007886d2b5e2452036c06d00e601b427a8a6d00e21ae4011835513e6581434f8a35034e000c2298273136e0a6c18b4073804601bc007886d2b5e069a036c0710d72003c0368073094e04540ee843b004601bc007886d2b5e1c7c49884ef12050776038800f0836077208ac4a700e21ae4007841b022a0776291882125161c0a08ac00f0992224a011c36905fa13d450d8053009e045424d84a500e2003c20d80510042007c011804d2d322cbc344850928a223bc0ee82a1213605ec7cc4369873e003a17ec1150f7e04549f982fd00e20da4417894886d30bf44ef883913490bf63748053009e045424d84a5001e106c02893411126148c9598071001e106c1c2411580e21bf4007841b00a204540c3819709ea0bf41b484a50a1e203c44983f30a4e20849458385a686279c22489ac86d3143c02880710dfa04540cb8053009e22fc23c836905fa13d40c3800f0836224c1f9852710424a2c1c243f393be26945ec8a0a85fb04540cb84f51436061c007841b05fa222439d85270a1e224a1b4d333101d0bf6038882f12bd0a8629492b329e904562858115029601c400780510042007c0268e150542143c9a083f309ea0584449835f0b4e0bf44fd8a6d13764f1421542fd85fa27cc6d58a4a85fb1abc34d82fc822b003c1cf800f0a1e0fcc1fe83690dd201c437e8725022a224c357869b09e64a842e186050c06268c451850d0b4e25aa1b4c0710dfa143c028880f009a013c29e800f083603a450d89fb14a229b44c7861f0d6e2054392834f0cb6330c4dd88930792133c1b495190d9605e40bb8f708a13257c4c9801714d913d600784c98e3e38521e5c04d009e25d21cfc53b0a6229ba1b4d2c90dfd0a863138e1484b7096c15087bf2552) (ReplayFast.packedGroup 6 0x75c28040558b321a8c37087cd1062213c43483c709ee30345f0844b25561b142b7801900aa03a2394c71f041a1c5c609420d8e2e1e6438f8003159e1c846c198a70a0e31dc106877f25ee04f4043808326da13a426097f71acd0836001871f0e2e28ec26898a71b2e31dc96385dd0baa141c34e8acf199a0d6439488f9094a02046d3413d8efe0bc403f820d11f204f41a984b08e531ad41848359069e0d5c368817502de218ca9a814b1b160a8c394479d80062f523ccc7170e3e2f540018d0c8efb20349f647778006069a3b6d119222218ec87e47598eb22bc23b2ccef19d11d660558aa3002e2aca38ec42916822dfa03ac63500e919be337876518cd19be3ac8c630eda31a438e866f18ad1db63ac871918c51d963ac871f18c51d660018ba68e3b31943ac8c4d0e3a319c34d8c2f27c220e461f9343266a31823acc7590e3e319a3acc66f2552315a337c66f183e1d6422d8c4c8eb3541c617466f985e1d649f388712516210433794f52b86313419c8b2d18c61b941e7860f0ab11d6634d8c648eab181c94b41c5838a0dfc027467f8dce0fd4073867f014107760ee94948397072c019474d887210cca2c874b862a0c4c0274741958a3cba0e5c1cb16f11cd62f78241047e030a140c21b134d04fe09f82808e5f56f4a0c46f59c3221e2124d48b04910a7e66c90fc853b0a74b30829e8b6300d42d841fd840e07f48da45d1846a608c39786f50ba2065c392472f846a608c37a85d1290a05d237ac4b306861bd237fc0f90d6d1be674181748deb5f944a746ebacee1d34a2b8d128dd312ec25c806e8a3f013444e851f0961008e01191688d6f52e419d4171ae5605c21c4c38921891ac67748f0902f63c62352c6c70be11a5e35984a710011a46114833902a64b544c48325102a19ac43d86f48a5b26a44418d8b131e2054296462585b21aec3974617aaf611bc2368b8d0b01184e21f87f88beb542c0b545ed8d5e186c4da930e8143189c05041e985b208ac31081e127824e44ad2883d02fa07a20cfc629033d0dfe353837e8a4b021c29245db8d3a332203ac67d00e9169e01885a68ba31b9c30945098bda142201fc6e7007d10662fb891a80330064af44397a9fe4d041098397003218b420c829903da1b14989807d2d0516c606b85b08b7b0d1c5d5437981a20de22c3c68f0d2115260ad8032803f185c00f4539800610b2180c301173d0dfe1bf83f33049135674184d4884b10946d245258d4e0dfcb67973489f31a046db44d586620ba4a3744cf880214e2258d1c5218e0bfc90244758786281a187c1fd03360c3c23a448bacc605aa230c10902c10a0624b86ab0cf20844a058e6f050200b4b694437828e130220bc637082d0c1e02583a1189d072e01881ca81db0ee40768b9b170a58b2165c44b0df1092e2818174842f5cb40189560839f378c80641818d8205de1a183fc807f1144174856e803f05dc01f80030a0e007c3d741178f921d0a045c2ab101500fe25884d10ece11dcc53871f0e421c5c0bb861b011602ac37f888711121cf41ec881d0e76060401f858d022e357201fc5f501561d9cae686a1186a341c1548a4726422d5c0e9803e822f02ac2c384370e8211842c684e909aa149c2918a49022d06063b3861b0dfe222439d8887103a35545178a3319fe13a425784212b9a2814104852708c2045e0c4818b1011022e268872102ee186c2588767314e022c37f888707b2207408b81811ade315c9688b7529ba2fc20c0c4d10e421d9c30d86ff11121cec441932d110e207439e871f0e2e0604ae68c2f19f6291c5a894dd1795060621b87410bf20f242748527170e133c0c380a90296571a08bcce51a8a35442c995cc811705dc268808b0d46045c1b88ba882ef12c426887670e3e1c8438b84531af210b40bb858f0302291c5b694dd17d1060625884d10ece1c7c0bb87210e2e35e4c5385b303020d04a6e948b159e073c229858f179e2a4c91491ab0bfe0f2412597ec83031c7c22984d10c3e10b437f8887110a0f6440c97610a920c24a2c8b1c82ef1344390871f314e354c67e8d71131e0f242748815099e052c9bd8b83159e4a642ac408b896213443b3871f314e16cc35187210e2e1b84252848f01161a242439451139e06042298d79085a1bfc4438885110622241ec87a710324cb439d821705962e0c67e8d7103c20f249f584e90cea133c2928177060d0b2e2c7869d10a260f487242179aa65d845b641818116121c344848b0972060456780030e3e629c25887210b664b1c283835106a60d3c2ea85db15fe23e4ad180cb145a2bd453382171ae60b2c3ea418189f24a9a045c6e10d4612e4225856f05ce0ba4045885701d2052c25884d10e3e1c8438b92c70a0e17545108175030e5c544a980bb0b7a35e40c093428b7b1d9c30d81810dfd022e22598a71b66022a2c1c24102b60cca258c4b1159e141c1ad894089631b8435184b108961b142b782e905ce629c38f92c70a0e17542de8583010a12e408f8ab68b7b12c4c53871f010e020c61045838d8a16f4a57858103da252c1a08a3726f512c635198a70e3e1c8438b85d10a0e4a242ea801f2e065674756937b0d120d4c0dd86d529fa160a00fc7210d4613446f898a70e3e052c50084b1105e221c44288831062207440c932d0c4a007c5f28be92b9a16640d346258156))))) (q (q (q (ReplayFast.packedGroup 6 0x155e00f8da08aab007c5d64539803e3062283c01f17bd140600f8bec89ff007c54b44f7803e302a268c01f1a15133600f8b58898b007c5e944b9803e3232251c01f15b1124e00f8aee8923007c55d4475803e2c121eac01f0c290f4e00f8c02866f007c65e42f581ae4e7a038c07131560bd419b83d307aa11661748032885f402c8218521208108468ab85212441041610481ff211502561ce816d02d6598c04a80e1017208c4160829d06ba0844af8940b005a041400c81f08803037c3e987a1085e01a415f43f18d5613f4735816e819b34cc2cc8d2c811b0234066849301590f060a28474876702ec4154099af2602641d943b98c9a195c33e41b3877206cc55443b983421c8c55141a183420f0420083f115524aac1dc8aa0880310041f88aa8880313f455081a107820ee6361851528ca0ee21f8c71903430fc455084fd07e22a840d092ab153d0fc600f8aad09d62abc1f8887128ce15640d08a9f153a093441c8aa926860b7c55343f1803e2ab44208a9b09d64d7c945873929ea052c9bd8a788343007c5578aad03422a842758d9f155506860d98aa9155e0fc400f86e50d722ab427e8627079e5b0c0ae81590e062a0c44192ad28ce15643048af706ca16440d0839e87e3007c55684ef15390f1e275869b0d66129c324985287830f041978aa087832a7c54e801f155a4f8c55543b9803e2ab4555869b0772220c9568d4b15390ee61dc8aaf15561abcbef8a788773007c53c8aad0e362a8c555833507720d0c54d43b9803e2ab4275869b30a621ecb648697153d0e2e355805108e50946128838b1e5e093c791438b84ae094c8cb4251a342478c1288f3886d7056ca0343618a8a194a0e4c60703910cd62758153198e21c4c2986690cd653b42664325aeae4a1c417431b8a8e187c3f5430f81aa453200fc721003d0b2e46283930b790ad656f8ab915aa066e36e819a851f0ef4b93428b8c36382a143c69d17fd01e603c858084cf00a43a583ae84c7098c2ad425f8df205ca109c0510669083e63d8b0b1b620d2c66841efb00236ba020c6f10de619a433585c500820c920dbd4ad013e11b2078c3c101e2013a0d9c003150506c62e1842883370b6421f85cd30b610fcc1b41998c3a57ba079cadf06aa354a06cc633098903567d5817b215d03468838fb102f2454a031c2cb005d017e96d85ab0b521d2c17d401581b203cc14380cb002a017c05a914901a203247c5405f9ca603cc143825f04ce0fc48bd82632256066c89d820f002a091406a918d00be165410981b122e20d8444d806300c21f5c3e887870fb606cc1c581990ae207ba0d8c3b9056a5aba02fc19b2276083c143801501aa032c02f9171077218b4aca81ee80bf394c079828704be099c1f8917b002a066c89d820f04c644ac12280d5231a01842aa862d03de06640d987890fb2226a00ac0f3050e09140cd913b01aa463402f80611ca6405400a914904c6099c147912b0cb2084caa381b6802b0a1c80a80f3046209dc12280d5231a017c03180611ca603447c583fb0bbe45ec134912b02221d6c3b087db0f421e1415b81b1036e00542c6838a81e703cc7c580d12292066c89d8287061e083c2ad828b2e36025c1ce40f381e60a1a187c2870cc245240688f8b1ca62e02109c5530aaa36548b8419b83363e2c06882132291066e0cd80d507f631ca0cdc2872cc609dc143809500c2394c187971b048a177c134912b03361e2c0d8430f850e08c4a9a42ff803e1c92143c50d04270d448b440d5842603548a4850d01a254d47c540f3812a5c6a06ac21301b203cc1438f1f01aa0a448b4428781b2084c07982771ca65ce4b8985530ae218bc143913b05fe15843c642ffa67e44aa143c0f32e2618bcb46865f04de0a1c2be8d750b21084e06c8061048a084c06a8f8b1e3e03448a4826322560bfc8a997390aa606dc3c287612ea6405217fc2131f1603441ab914884270f1c2869663078e14348a4824501b2032c72982310636454c22c840107ea177c1b5912b2dc2017c041821322760c3c17f9081023e04040b7445984620fd428185b68637087c1188e5306350f1e72980d9078e08c428443c7843a0c6eb7085de81b30c6c06c82c101b90366132918101b254d478f431ba302036478f966304cb29548c080d31f15075e0a38490827b059422c40558e02452200fc13d003e075c02a8a3b1762005c5d041d7803e04f402a86fd03ae388c02a8a3b314e1c7c33798750859075e00f813d00aa28ec00b8bb700aa28ec00b801f027a075cc3a98a71771075e00f8a3b00aa005c38f8bbd027b007c38f80550dfa28ec50880550e3e28ec09e80170a7104f6001813d2e821c7c6118cb914761a7435584ff0df617cc2ea9741159e1c7c02a86fd089a56bc4eb8265094a0dc46d98c07105e00c444388852a7220c440c86890aae176c2c58581063504f60eb8acf00aa1c7c37e8a3b0d5e000c6118ab90946181c1e484e90a0e4b1cc53813d0baa177465c8359069e0d5c2a288f902ea4a5c07082a30b5d075e38f81d7041b000c64441d780aa1c7c51d8017000630ca074c0170cdd015610687170e422fec38b820d314e30141068717159e2a643948a3b0f3210842688717041a629c5e186df0a0e1a8c1148055234a0dc40748be1014e4ecc5f740e98bf218dc955942917de12ec25c83c91842) (q (ReplayFast.packedGroup 6 0x69a260d1571f6a61bc0bc933d221501b626085931a8218ac0368c99064a3112315c06d19321e6419c84c08b270cbc28f87991a3613ac0368c990d22130228fc71b0155130626081a680db01b422d8d1a80db1e6428f859300da35022c9c1a702ef06840bb451f834e000c2298723015513063158ad70f321c8c38c80ab1a8213041aa8c451a625d6ca3344c18f3213bc4c544b3a1423d9c7848ad101190fc60b184b286ef5034a7d940a83431c6c0d080ab09821a6c1f886c10d861a241a1845b28a24a9ca5b87dd06ee147c9f08d4726a62da228fcb4f26a633c2260c1a107e21b04361868906861c0437c9451254e52dc2c9862e86ef312c9f08c2c867f0c24a2c41a1867e13040d0837707e21b0436186890a3e129c636845b28a23144595854d1869147e385870d24a5130634484b8885713bc2758c2a86ef001419f871908590cfe385868906860cc495382410bde1794a4586c128a207d436194b709721a1c33c8719067e0594215835d13ca2894260837688571a241a183310cf21a1c361948b0d824a9c2f782410e32055c01985e50baa0dde1bb8470867f522c0ab8033085617541ac88af067e5254c36843a8857522c28f93e90855147e1ae87e50a3d175687684368b271f749a9454d8c0e1d2225cc343129d128e1b98d2e87e31a24be686c313161a241a1833102be1b041f886c30e361a8c61e80ab1a462d7c68a81e109da212c38c8d2487e30fc436086c30d5a1a241a1894f0e32128c0d98ad715a62b5425c97cd14f912e62c985f725a21fc40f083d9109621a428d8df689470d0c36086c30d12128c6228d3528a24a9c5b287dd03c21c2c8e344a387e21c641a186c10d861a2434d84a31a665144953833116c2088c0a5815f0c3a12e468b44a387e21a6c38c83430d861a24251854d164e310c30e82ab0b260cc48cc815f09d630ea2a6c3f10e32128c1a186c10d861a24953833104461f740a5815f0a9a2d8c68c81e109d616a642191c48a9b1a6c36186190f262d7425cc4eb0912262a251c6892f990fc636185070d861a241a1894f09461b042ea87d70f3253743e687190f2616da156c18f03260dfc1f98a59009d083605b92b68183306c0608003176103066458c89055a09dc44b83c7191e12e41068c850bfa1a7c35d8965105e2724442888909e632043dc88190ede139c1e792ab2d86262c0a584a725be046495785db0b3e16840c28481019e22c406042ad878e323c25c8c8b1912083464285fd0d3e1aec4b4842906924d34442888311122064956876f28ce139c3918c83139232041e792ab2d8a262c017814b25be0464957859f0b4206140c380cf116212d405d81ce841b322c5d8820d09720ab4558860517620f1c647869b0d760fc42c585a907d64d0c9a2888509ce206436686cf094a0c2446043f189720ab45588605078e323c34d8723190615341f5861f07e2320427594692c410fc625c82ad156218141e38c8f0d361aeca51982107e11536a7f83f1878e323c304872317621aacb7981bf0ad212e41568ab10c0a1a6c35d83c7191e12e464189c919020df413983f0855b2ec4a66858b078e323c25c869b0d7625944b4889330920fac21485a9191217dcaf285e106ea0a2c40582ad0276146c2a648978e46320a449d849299a376421443c7878e1c6c64143c78972322c449898b065e320438c83c71911224e64588930e323222449c71b097217dc31b869b1126320464184eb0dda21e41b183d9085215cc1f592d11835224e1e784fd2df922463f883ea8937063c0c9849b031e06dc0c988c302fd223e671811a911b1cd41994067a3da445c90380671e81222e6798ce709d61342143c453050e1c5c250c88b094234149f08d5a911733cc9f08d4889431064229888b19fa339c40284a09117114c35994a909de21c4490935f100a4fb46a9406980d235cc256987890fb000c5e14395872a2bb243ac3c3028e013a3b6c5c3191117a607a88c70c7617a43b646ef8dde4432271c029005a06aa0f7c35b09c5007e00f81ee841f007c1074425803e1092180c01f0601161600f858490db007c565486b803e2e2a42dc01f10e9215e00f9800864f007c1934855803e3102428c01f1bcd213e00f8e10909b007c6f74849803e3022179c01f05e517ae00f85ea907f007c65b483d803e2b0a083c01f020d1bae00f86ea814b007c05243e1803e0f821c3c01f070d080e00f82029077007c44f4833803e5b92416c01f311d20ae00f93c4901f007c9e6480d803e24aa404c01f125d200600f89f88ff3007c6ce47f7803e25723f6c01f12b11f6e00f8c248fb3007c62947d7803e311a3eac01f16e11f4e00f8b8e8fa3007c59047cd803e2d9a3dfc01f1b311ebe00f8b088f43007c6874799803e34fa3c6c01f199d1e2e00f8d808f13007c6a64787803e2f023c2c01f13211ce600f898c8e53007c6b44725803e329a390c01f1a391c7e00f8d5e8e2f007c6084701803e317237dc01f17f11be600f8d7c8de3007c6c446e1803e2cca36ec01f18f91ae600f8cb28d47007c694465f803e31e2329c01f1731192600f8db08c5f007c5be4615803e2e722eac01f1a6d173600f8d428b8b007c66945bd803e36a22dbc01f1a7516be00f8c748b2b007c5ca458d803e344a2c0c01f1b5d15f600f8b0c8ac3007c665455b803e35b22acc01f1ac9) (ReplayFast.packedGroup 6 0x7cc1de8e2b02ea05843fd84e701ee080c217874705aa1ec406a41a384ca040431381fb003a143c24a81a284170424473862705a20b4c1a8835b0416143c12e8101092a099400e81a3ac2222541448a3d03450996042933c84bb0424105850b03061ba41a8871905920b4c12e8433071a1c144668689254e388a12ec10906b601be03783571b7d082e08488e706a20b44169835b089e08140fdc62702020074b088895082a242c67580530347522c1e541218a7221343c3410986a20b440c181210e3211e416782c905a60d6cb6a94972c221974084948b08b6349cb9d8af90a2e0bb4132812907ba30a418789b1075a0972084c7191c460d441ad82d12daa2254b0882c905a6042444780a08213525c1ad82d12daa04a41a8865d2c221c64167853d18520c3c0848b5330de052c1d6820b034e20cc1cf8301176623ecb7d818b0969048638c812103460d441ad806f06ae52dc0a441a3834613f428181830a2e19841a8835b059e008c2f59226824302141ad82cf03f6048445385f483f70b241a8835b03f6011c102425d896a0b5410585d88407069c419885b15ce187c311882b157e0faa0fdc1a309fa140c28b41a3859e0b4c1ad88f883070b3c16882d306b60d5c32b865d0c9a552c97b82f10d1e068c0e5868d077205aa0a0d32f2c6e262a095d459069101a603484b4819713fc54c8a8306762a2c35d87c32a6e5afa062c69b095a13ac376892110f60eb49e840b1a12209e47b34057826e04ec8c2404b84a61bfa023c0471a4e03941ae809500ae0274b3185d101ce032c03f80812916001c45580b103da3d048b491ed2192471c09581fb009502c64fe8d93260617942f7840f00bb055c02dc033086201661c9836d0d49015e0d09482808f011cb318007012a6024b9594110a1a0d74040922721923d048b491ed0256094c02581fb0402471cae291a8809700d49269169009606349ce87750ef24e3c200841f0161012e92685190aea008c10184630c6e14fc9204047acc60254a0897b900fa17d41e784fd25f500a6455848a804f18dc17240078092012c00391cb07f6009c06280470092474402b805d00b600a4b509022808f01240038e7b0096472c01393f304d6097487b91c7052e179c14891b504ee011c05d913b03061dbc0a08977237e200402b805900ba016c024833917121e0c4548f2b04d246420a0c049238e054c1a281971332263c4bd4029809601248e580ff0a3214848ea814112ce123436a40278092001c8e380070092598c795825d21ee408c1a891b5069e46fc62491b8800f03fc0038299004d001e025924701fe001caf894b1024a00b457d835c800f10141fd825d000e4ffc96d8029005a2becb0b9117244e41348f692072352093c5144029880a0fec9ff80ff28de502c08f808303e60a341ae4027850e0324014802707a207d41cb8124850f01fc03e81ed005a047a135c25d01fe4dec13580e3147251ba135c25d26f6122a12ed3f301fe5ee412e83411155097612e80ff27e65ee4135840b013a0404a45843126b509ae07f93f302025ee4135948b00a509ae07f825d081e18d4455425d8092012c1fd980923960a6492342598cb21c9a0f8d79502d50746262850109d21bea0a2c69b069504261ad81ce819b02ac043c25d0e5213a43d0403f807e0332033c067244d00fe01f819705fe0ed41df83c3007e065c1ad85e3010e5b1428b8bf6810f064c0a2837f06b60f0c1df88990776021c01f835306b2061c0a5816302ca4adc22f877f03a24a9c12881b3122e20ccb7d8a88807f033438c803e819b065cabb403f800a1b8c1a9819706b60d6404383c307760ed4a178453007e058c0b2845f25ee1d5c06686a705f2065c25282871a4a34cc2db8d1909d61492066c45f1b7a38147358109019a1cd495340cd885a0b340f882591c5212c4135883f0bd500fe002845307760f0c04383530326065c1ac803f0d2a117422692f702e6283c1b0403f86b20d4c0cb83bb000a114ca1783b5077e0f0c24984e702d213f4232803f019a15a4b9a961b0be652c43ab842d25b638a4250869b0dda0ad443b83390f7232bc64b8af3194512863438560819b124c1a983bb076a119401f94b1019900fe0d0803f111903360cb8005285e114c1a983bb09fa05a427383bf0786021c252875709461db4343869b0832128429280cd12411a1e2ac84d102a62852292c4530d3610642508e011241128e216845306a6065c1ac84a503e61ecc427895b0d36128425180cc8927065c002845306a60eec3b584730d4e1aac1b0c42d08be0cc4a6d8be917ea2f6c5e7836117fd07f68ef9033215646d40fe8eb488cf1a1c84d42f385e61494249406580ca0ffc233427186b251620dec2c1046218446808271037a084e0e18503016e02d4109464b8e46192a3ccc5ef30b90b1e16380c513391e4e0c78193009d1d2622580188a4b1d2441e44df89fa137a0cac611116e2d2c28193f114b214941be81950066056cbd0474985e613b456d4451870e13b42778be2889f10ccb4b41918a06064425f824b292a02d40d5c44f08a206ac02844dd916213721cfc833002e0c0211bc67d02d5071ea2981c72b7e0df411b839e8df337cc9f346c18c6206849a8460b8c16214a351c63705fd1a4613c83048d0f09e47b74171acc605c2315d125210a05ec7c84593a8b2))) (q (ReplayFast.packedGroup 6 0x87c43a40418792188c8d78883265a132c338866d0ea900be09b8b7a803f13b4244401b80820bfc00f801b008214640cb8503005e620c05d402f8082061200dc0bf008200bc00d84ed1a190106017801b0e360784082801f803e02fc017801b008203cc666887102a64d7c96680d509da0c8206ac0bf1a19010602080c101aa0774438935f003e00bc00d84ed0b86079c9da8c97087a145400c81d283bb007c017801b0de613b40604041805e130c00d804109da07720f0c4ed0986222a020c02f02a6007c00d8c6f0081035600d8603078d007e0f0871b03c62fd45e7802f003613ac06a8319003e07840a98603274e522440b881517fe1edc43d86110dda0e6433594ef1639078e01780d502a6006c21681f306aa10640f18d71291233ca0f1c0d5005e006c27581e300361a1437641f381aa006c19c802f15d62b1c9d3881510f61a149f341e9ad7a078e438935f259a531a0f0c01b01aa0ce40178153017e304c58383551b2e5224686419183820d543558503032e06440ba885f016e01aa06ac01b017e00bc06a84ed1a1a035400d802f09da130c0eec71b1115035606a81050eda035408281d303ba1c6c2b98c9683a710a41f581d303bb114c017801b27c603020e9c42d005e006c38d8c97195e112c2298373197203043538d09106e1af428a83830639041600d84530d3600bcc30810526f6052c12385f30dda0626438935f028104161a19861296e522c22981890f465d2c4218409072604146c8418980361a6ca45802f03124f840e9418996c6062469941d396aa34140c4c42d0ae207840fa85a881ab035417f4185817e304a06ac0bf199a1464281819701aa304c05dc02f017e34f421f81030175035605f9883182502fe06a802f085a006c05f882f1072620c5e7410582ae152206ac42d005e006c417883919e600bc216882f11064ab400d88392d7a33f45e780d50d0a2c0205fc42d020a1aec017801b105e02fc41c8cf30d0a5812082c42d005e006c417888510721ee44c585cb293a03042528bcf0a0604120c0c9d305c222d2082c1dd13a503ce017801b0f22343206ac3552996006a017c02f065e0352017c02f05fd035601782ff08a610b400d869b17d205dc65180d506962b7a06ac02f1a92035468c842d01e6060443b8871259a2fa40bb81e319461e9c3e581da81e703cc65181a106860ff45f440f380360ce45f480f30a8a2b7c0e0835501aa3464229802f1a92129c4f489ed0d3610b408181190cee110c0828fef218a00fca7e9077219606240c5859f0b421d1a082c71306a20d3c1a9908121ba42ac85a812916f653f42cf90e4805f4aa4017871b0a9500be00d92a919ce180c38d8d6713d227b406a8d190a3210b422986b50d36046441784f3110a222427388190ede00bc0cb8be905c251641a694dd29c6201c18481750296571413186cf0da25bec0c28105095612a41f741a38726162206acb0317d22c0c06a844b003617c4a6e86ad0d862db46b384532fbe220c9568ce72952620c6a440d5885a2c0c65181a303a6006c19c8adf17d2070437186c30bae0b8c1b181ed01e64d046ad880501a9074e58181a30e3635240c08871259a0d8c0f141a39606152a0c1c465091d060600d94d719cd03565b681e91ab502ee53294dd172e05bc216814b0d7e0464b1b90c720fe204440b83510f4e1ee43b890a9293a120c0c283070d21007e5de83391525006e00f85590302158406a878b09a24e9c00d80d50f16007c2ac8815131e160440b87b7030215840a985af068a4c942ca401b803602ecb648580817702ec0c0c01b30c20bfc06ac01b31061c5a00fc32f0b02007c05dc85708a5007ebfd801b8b5e03542c0871b0f16007c2b0801b08a5007e05d80d50b0206042ca855703c2068438d878b0b6e04641a197f308a6156457988030f5a007c2a7418181aa16040c087168213052c26f40d58e2e035422994dd10ad035622988570b6e046435f8703110a1e9c38b80d50cea0cfc18140d58b6e114c2ca80d50aae215c35f8703110a1e9c38b81190f72007c31186390906129443683830c5a24742c440d58d7e1c0c44287a7110e0f64311811903c24f04a6783050cea1b2c31c40bba9ba1c5a00fc71702321afc0e9830506121cfc16b94dd05ed006e21682d9063216dc25380d5003e1564226801b0296139200dc2d902321afc08484810706006c2ca822b0175006e1c1801b08ea08a405dc3b30af1006e08c801b03b602ec0e981850a5252ca084c1190ffa200c6c587710f5a4ae4a5088d1030a52cc2ca822308ea02ec0e982c10565035621f8af302a61b2204dc16708d901be11284fe80570e44144401d86a2026c3268109003a00ac1ad88950dd201bc16782d3071a23343418ab4813700740c181f8805700740c181f906a21c8c326835b112a584400e806f02121c6437482cf05920b4c225816b02de598c27e97950d1a026c33d86830a820ec424c401d80de0424374844b03060b3c16882d306a20d6c06a801d112a193432e816b2f2a2174015867b2e2e0e0206ac06f06a20b241ad88b902d501be084835b06a20b4c16888e7034601bc08486e908960d6c1a882d305a20b240c188e7034638cc105862702961c64167808507360dfc219838d089e4e9446281d9147a1c1446686d7117e143c33e83c50d124f0c3f092a703f2) (q (ReplayFast.packedGroup 6 0x4b4c44288190f4e221c40e86af079217e408b8675087e07940ca858b06ea17841858394832b1a9cac981948427024c2fc80250cd2199434d80f30a0214e40cc83c90aaa045e30d8611046a4b4c441932d09a6052cace81950b16202c154826d0426578a049c0930d361312049c09305ce0fa43578319048a131448088fd174217dc18597db0bc2202c145833b01be045a173c3e906ea024e2cc858b17962d2c35382e70126564c1b584c885cf131417383e90d5e186c18c82450bee066448088fd174206542c58375061606f4589943d0bc2202c145833b055e045a1f4c02517a90f860998aa522a50f56be4816e826f32d462f834b15e104ce09b813320290f4607c847b0a361e02069c81d0c820eb498882830f1e08943cd883528f21ddc0ea80d309ba38fc89f881f061a0f5c3f943c78366124400b87ae87871134ad78a612d8a137c2438368877f56bc27e803f14bd0c9619c832484b31b94355844d2b5e13f49558e6b08e6275c15286d502ea57043a5877f04361c4203cc25900f10e56ae6989f0b9d085605f8203072a013cb7f821503410a761188a7f053a53aa00dd87f0035009631b802481d718dc075401d803a006a1ded71700350ab6156801a841b083400d414f829e006a147c637051d017e02f801a87771d3400d41c5838a006a1dcc67f00350286050801a817f02fc00d43b58a82006a1d9c6370d090ec631b8572820b041400d43a79702006a1cfd2bb003504c6098801a8003000400d43998fbe006a1cbc6372f550e561f9801a83b3076400d438f8f2e006a1bfc89900350d7e1af801a86ef18dc61b436da63e006a1b0c77b00350d3695b801a868f1cb400d43439bd6006a19fc3e900350c86369801a863b32ec00d431797ee006a183c63714110c1631b8a6a860718dc29542ff8c6e289217cc63713c90bde31b898685cb11f400d427d84fa006a16fc81b003509be31b826e85af0e3c00d412d825a006a16ad74300350b4e16f801a85a34fbc00d42cfb0d6006a116c22d00350b2e18b801a85935e5c00d42c3b10a006a15ac63725450ace307801a854f1f3c00d429f8c6e1d4a14bc6372cad0a4631b9404851b18dc95a4287908e006a13cd327003509ae2d6801a84d316ac00d42678cba006a132c65b0035098e32b801a84bb195400d42598c9e006a124c6470035087e314801a8437189c00d420b8c1a006a101c609003507ee31b843a83eb0b0c00d41f38872006a0f8c4330035079e38c801a83c718dc2d941cf8e46006a0d0c663003505f634d81a68027036c00941778e3200920a4c69b0fa1041e1c8849e81ab13ac4d4407380062c5a012c0d50b1600941a180730342006cbf996c90eee1c6c083817d02ee05220bec62f16d22d7c9f18b4e8293052434d985310ee206496f8b148293194c3ea87cd014e133206ac34303425fcc012871b00e6041c1a18583291601440bb80d502ae00cc38d802503e65b2400d800500e605245958777162a129c220862e829349544ad86a71bb5035606a83430b060ccc2f785dd253e52ac31886e704b205aa06ac3432916160c00d80050c62009438d82710326349c06a8333066217742f78681018613e45358413253e4dfc6d940d5804a0d0c0c98d270c62522c2c1801b000a1c6c0ab8165006611b41b2837b14d6260a012c34300362194be686810d2a00940b2800508dd0096be683430b06030c174869504764dac31986e701aa101c204840d06de03ac03c814907aa076c160802506b905262c1837d018503ae2af828e81ab0d0c2c197cd0c6608ec1a182a701aa166c06182e90d2a522c0298247072601e4165836f0abe5ce2061c2e708b102c637d8be3179252245f840738036000c05883430b060d6c00d800500e605d40b7936d01d612e43f04073868602c4061815701620d0c1ab835b00360014a45803302fa12e427c837b00e60524b6494b682fb0d0c058948b0066030c0b3835704ee5cac1ad801b000a002c57c871b144a2794b9d87e5023e1fd471582ed02fa1a9c2349737074e0c3c3d893890ec204440e7417d84ee02c44f283430186522c028801b000a0684373856f08e20cb41be83e10e1e1b02061c35b253e07c2058c34303c609dca45801b01860aac0d081fb06620ccc1748241006602c42d381f48163006c06182ab03c607ec1a182770326349c26a81e703660d6414f851102fa02c20fdc34304ee064c69381e729161c6c0af816503e607d4179831e83e7055ca45815b006606842d341e7868612e494f8165000a4db20f1c34303c6079c0d087150bca0ddc1ae41e783c61b9c1ae84970d02503419841e383c614f400d80c30e3609dc0d0815b02ae522c1ae80330b4e000c00d81f930da50145a9863b087630a20f1c2770036349c0f0c0031101030e1a180c2833f05e47d340c383c2030cbf58bc5281a0d72061c1e104ee0684373966303c61c240ad8157282218c4a418409080e020403f948b033e00cc061805106fa0f84196856f08d205d20f1d6c90246049403e8a3883c309dc0f080e31a4d078638d801b000a135407a815b02ae0594a45936d08da00cc953837b06ce1794b8a828883bb0c641cf40798d1201e20e9c03104cd074610d891e833f518c124419988a207420c2c5f90331041611c819e81e71a6c2c240d988aa0e5206ac34701b102fe042837e8177) (ReplayFast.packedGroup 6 0x14e01c816b00560d04a08807f30120d3c1f0817509ea139c0af832b0652052c1a8850d02ee1b9c18c86a30436027c02989f70195014eae28a1903fa08b410186a70b2206842b783c50b16283435686c7278612940d3805304aa094c4908dcf0a724a5c3e8405389fe2a645468a91150e05f498c403986a600ae026817700561a8c00e402b809a01c40bb805300ba00e4a6e93032ae20eec2f2823f048223241ae940d00b6057c0ab809b005600ca02dc15729ba4c0c12080c901020d741dd837f047e1794ab88177006601942dc807900b604c203cc15f043a145a032c5ef0bca4d041c981d7032a03ccadb403980ba014c0388039013a522c1ae8881282208ecbc19451043e091cb0b82e900f100e6029835f00ba00f4026807102ee1b9ca45835d047a503431582052fd661bc01c8201049e06cc2c1815f02ae026c10d803312aa0e44422828901da4b7403286b109662d4c15f808d02261e7caba8fba80bb014c01e804d00e2522c2c1815f02ae059413880330112129401f80c300ba1b9c243848504360a241e6884506c20cb42da40c3a916160c0ab803302be058c0c3814b02ee583c11d9783025a585412880b105e62a645dd8a8a8113522c2c1807102ae00cc138816502be3a0c026817700ba145c044957b020d01760cc925680a705dc351804d80e2014c02e858302ae065c0e7948b006601341ae8531281a030c0f09410818730a4bf5863b16a6030c1e6862d0ee5030e148800303f1013601e807100ba5caca45858302ae00cc0e7819700a60be411a804d00b20d5c297830f071203640d3828d0d962d4a02cc003039d01360e7805d05fe01c4b95948b0b06055c0198177079a01341709303050217941c28059082501362c1979500e20174b958197039e08d4a45823d0c5605dc029815f05fe130457c814b06321ac412b81b306ae14c429787fb009a38ac065405d845e014e2818071032e014c1029687137200f40ad971b04bd014e0388177013a014c06180c92916220498185e500ba04c2061c1d129ba01c4281819700a6150c01e81cf013a09bc149948b047a5144340868905d2030c0d182ef060e0d9c2b6857724b5014e038980903a201c4c04823b0dce177c04e83fb2916514434a82e900a6030a038c0710a065204038d8ab253e05dc373937b0b060cc419980c305d2179408f8c8709aa330407a80710a2e21141c8828901da05ca07ad29f023e0d6c0b494ab06620ccc2ee98ab0d02160c061826906ce50744f08251036606d49bd8c8709aa03d45218cc1031e064c34485a7108a0fdc398803f118e045c176850511aa0eac46e81352c524c6c2888379158909a619985ef26f6160c08f8c8709aa3304198869501860dbc344817708c6127c72b411f866617942ee833105d24dec94f86e702d6598c29e811f00fa1a32131ca8b09fe2a649be8a76847b364cb9d835c846b503499e82ff06b9014e02982c105de0dbc1be883a83a300f4281948b0476065c4bf81d0845f140c299803d058e23e20e8c1d106b908761be884483a3074449e408d84020232104c2b3080e09e20fbd7af29e101d60638075047a098c15141f5985a30f49fb8c4a825f1f4c09784cc81df054c21f86b305b2066c08c80ef0f4a1ff423f406d8f421ca4036865e825f18642a381530bf20f24210870710261cf440e87eb31422e1c257863d045608bc2cb95da80db00943c682d9025e194c38d8363015601b43e086131ba61eba097c22b0c16147a087c26b04d2013a07ec1f530e503c61e7859081c713f4226836905c65b0c57b827281bf05f437640d786b205b2033c06702da05a41ad91ed244e413486491171e82094c06b8a5c80cf05b40cb835b043a330475880f124a60d6406f86a3074e019a06fd1ed02da0d649038207222e330400380e3249a037c826859d19ea0eb46e683c124b503c607e90c9025e05b41ad91ed222e3ac40c78197043a33041fa83fb248e0e84078810f1e82598c351838e821f33040038035011e0bd4129922681e307dc10480f124b503f6926816d06b647b406f84a5222e432407e8cc1000e063c0719257209a0f44b4f846d021e491a10ec16d06b20d6cb6481e7007e087466092532192496c9038a8f0d960fec2bf806c843b05b466096c9007e038c10e81e70e360bda10ec7a324ae494c864904d249a0f44923928d08d9084e02280071ef506e612e83b8826317942f78130832b17942f7823b0263142420741178bd20dfa079c4d70375026e28b820481270acc0fa879907ea053a01ec03d02ee08d4049834d003a082c5a586e701e6086c1a3813105960f3404d86a9067d03ce04981cf16964e6422d86e7046a024c106820b01e602841a682df003a086c09881b9063a058c0b396d5009e36fc1cc819916d503ce1058246812700943518025012614e430d84c5034e08d42708501022e0f2434c80f304261ea42818611032a141c22584b7266a11ac15a8565043a09b2049c1a7004a0a2c270827b012625bc5ea428b804a1a8a13dc17d0a32009413d893317de13b49f083df17c24cd4606427b8bf20c6412286af2c4627c4441833b255a1f246a59853121224342f6886b174606540de858b162e0dd42f0880b05160abc1858742822f009429c8809101a14042aa86a30a32045c1e9827b2a4656b4b2289af061a0c2c52041178c36)))) (q (q (ReplayFast.packedGroup 6 0x139c01c8059295221c49af814117ad00360028087001a14bc28b400d810e00fc0068013069e0d4401397930b7e081c04585190a6a14ec01d842700320f74c0a803930f203dc8c080af083e29ca045c0050d4500ee01f800d00260d3c013979306a216fc1038975000a146429d8ceb084e10441ee812930f204448c080af0ec2287cb73863b18b226c42da83670af5009e01f80052d36009c0b74013840a5a6c1ce400da92e00fc002800d06a203940b69411058a1a8c0138175097a12fc515400d807e00140068147069e1a8c013816d097a02740ba966301c2237c14e80b8801b00340738960801b00fc06e800d229247c48199879084200e2006c03f06ba0f84002800d22a642d4351903b0a32004a006c03f000a1a8c28c800d2102092c80a966305620a6489d400d807e001400687750eba00ec85e955d208d00ee4e08207000e415451682db20a21a8c14f824b203a598c12782770075021e00292a90d4501b60fa870080d719242e685c50dba03bc2ad853906aa0efa007c6490ff21a742e686b30a321714007855b0dd610fc2e386dc801f146403682a50daa113427e800f0a721a2433c806b028e4bda007c51900da22b40ae84fd089a0f3c372803f00ca086c29c800f0baa0efc03cc71102e901b603695af0a7101b62e285cd0ab6192407786dc80d3146401c855b0dd61df2032c059000614e202cc32f0e36016403287890fb21c84416806d082e048c03480050a6d01b63c4803908420014036926d0e264922036c72100d3129c036406580b20194001850680cb00e438d806500da029c07786b880cb1c04053865e80b31c6c19796c9007201941a28515007217e402c87890faa10843a487d900da1fc438f40658a2a17e435c81b108421d243ed889100d9016601c80590c5e0ec4097405982a617e4115861d00b24e9c305867310250166380806d0762611c00184f6807300e402c858d03ce01a402cc0650e3600e402c8bd480cb019403c808700721e72043c0390116139c688869b010e33b400e80c118720d2c5668bd504161ad4226869b00721b9435583c32b5e0d54a2d814b02b21294681847305fa17f41b882b316b64c943de93930f75022e01c8d110d36021c67686e5003a030461c834b159a082c5ea83c306aa516c0a581591a060bf4a3382b310e2131c5ad4087807233e4060803917aa21bc56684eb18720d540f48d0280f301940608079010e079c4c58a310bee054c2759637102a000c43d80de810f030403c81e714620cd40018363162501e6197808b03cd0196015817700720d3ca2c8bd48073021c01e8065039e02445e48091010e00e40af814b00f202344138bc68123021c01580390656274a01cc087005661ec01c408d810e0064a7a882f164900e601c8a8700f2139c3028ba102fa546a01cc087007205ba032c08708b6000cae18883255a023428c95c30006021c0cb804d007a2a1c0438ba10d760064589835111064ab44428819110e01e42fb861b0db60194155834f02fa034c06f408d80f217dc1c380de8117000c5e34089803a0a9a043c0870182022400b81a681132e84043c079010e030461a869b0112209419c87ff12f102260018087186a1abc03c8059185a082c044886310c24ab494597df164a0b4411884f10cde10aca33408980f2021c61a869b0d5e016461686fd0112162c36684a506aa06dcad7866f06e210ac0ce40898416021c03c8059185a0304044823109e221043b2408980f2021ca66866f0bfa0074105825b28b630d434d86af00b230b459297df11062724956876528ce139cad7838b038212946d981ed0bb60b3c61840878006073c06080170d7601e437e8003003a021c31283391592071c67f869f0bfa528a043c0ab00061aac27380872b5e113495582a508e6275c1e1825906fa074c13940798dfa0c9c2628071b0f600aa034c0030989019635d808a80bb1b94078405784064be2021c01d00860154103805727f100c601884e280b727ac6a74053813226c2025c34f040900661a0802a802b00e401583410032598c00a901507ba014c7ac4015805600641a0966300720d4400a85bf2292067c527910302ce5a1c6359878802b00ac1a780190682598c01c81770dce0c6402d8133040e012c13f816f12ea139c27a805d002a3e2c87780452ea203ec04898170b3a1d6c3b186b70ed21ed43e4825502aa0c4419e86b509e603145fd405d89ce081c06d805d042601a40c189bc80bb036c103975101f6605c3b1875d0d6e1ed43e4877504aa0c4419e818d0d6a13cc49b8bef018a1672025c02b00720d3c00c83412cc6016c09981770632052c0af816700962dac02e80db0196093c4c095c500ca05ec1588f9880cb119c58b87d109d6270202ed0811f160ac407c8add0d6e58546b1404b8096006202dc0d122a65d1c0b3968701b6485c909851d30f1014e0bc8fff00974cf403e87e0803300ac1a7803902d6012cb43800b068222ac9ad817509ea139c0af814b02ee098c00c8b1716462c64a1087d0803305d4273816b02be05dc18c80190a720cf428087c50f8e01043af87510222285a00cc22502ea139c0b5815f02ee18140298bef013e00645ea80df0dea3032029c4f3034d012e01c816b02be052c01583510a1a0d3c0bb831907c2012c02982eb0b7e094c065404ba02a452478f804b2101) (q (ReplayFast.packedGroup 6 0x19400b87d880d7139c018c0310d5611344eb835508e65704b6282732b5e4aa415080030dca086c28785d5007e01e2002c00500d5003e002800e80d300140344133800a21f2095c0050255048600281208263001426f412f800a0772096c00509350496002820e824700140db411f800a109208bc0050769044e002885482230014428410b800a06ea04fc005013d04260028832820f00144074101800a24da07ec005126503ee0028abc81f300143fc40f5800a1b1a079c005175d03c6002834881db00146cd40eb800a3342073c0051ad50396002851681c7001459140e1800a309a06dc00519510366002899881a300144ca40cf800a2fba065c00516e5031e0028d608187001462a40c1800a1b7205fc0050c9102e60028614816700142e640b1800a1712057c0050b7902b6002857c815700142ad40a7800a14e2051c005181902760028bc28137001454c4099800a2c2a042c00515c901fe0028cbe80fb00146ac405b800a3012019c039015600cc03f869f00fa352c438928b2a22001402d803d010a2fea02dc039000a01f402d8cb500fe5dac60e4095800a026203ec07d00b6327401e8094813300340dd409580fa016c64e8be3010b00cc2a9818080b701f418c808500b602aa042c005010a00e437880330123054ca444085810a005c05540858e02021401c80ab0d5e01f4bb68c4a811f093401c4085800a317a03ec005010a2c0c03e8319077e388a042c08500060214581801d0416096ca2d81ab09fa5254150803f01190216002807d0632388a03ec4fd2556001422d807d0006388a03ec08500fa4fcc046c00509fa06ec105801d08b6113426f839902b2136c1188435069217541ae4085800a116c6498c1d196a061c08496fa80fb001422d8c1d196a00cc03e85fd01561a6c1df85eb2eb900ce00280ab006632ac01e818117e100ce03f8085000a02ac0018071011a1abc1aa87590c0a1a6c01c8091012a0c2418a831306b2013c01981bf011e052c04c815900b613b4a6a405b800a016c64e4099800a1abc101801d0d3602640ba84e729b221dc438881925161b3c2c581cb013a028c1b697df0e390266059816706c9023e047816e8067000c10183550d4e0ef41a194e300ee09241be868f05c600cc2c38236809f02fc027409580060074178835d031e064c0e24091800a01c404683550eb202ac1a9834f2a964bdc34480e30c0a6054047c4e709e502360028355011a02aa042c00500fe02145fd408d8d3604da042c0051c462e9422d8be32ed600e2041c0050d45020600286ea80ff1bec0028071109202aa03ec0050156116c424406d843e03f2032c4ef09d21c92031c8c30efd016627788732951014698a94a880771ca43c687c10f5d00a60f881f30e95001600281e6804f55ec6c38460804b1f4415584fe800b1c6c002803b00c6009401485150e26144c013805900a23ed202cd03f2446455c06781792216542c080981506060844c3c4051af7205acb3194f100761b8c16081db027e0d72013c0271c8e0ffc20497af01ee42e49109223243e40fc10883ab1c6900a60318029068a489a014c03b00c600a451386ef013a009437180c92cc66024040807f00064fcc44085c9059a058438681ed1b1a0ddc1c080392f4e15dc4334029805200ec3718123024a4d6c0428083005a02540b5816f068a1c34b31829703da296c2b386a7072e5e9a014c6310e36001401d8063004a1b8c361836300a200a402c933d010a01f403281fb2c3101961e584171b59016601d8363004a018c002871b076205ac0b7877708962ba41c1838d052e22cc01c805900064a4443c83d9076e2fca028d533144e127437784572f5d00ee0328713000a1ddc03183591c6201b401d808f018e0194204808d000a0d6c0f1828f2b3e0fe4028846d09f20594085406d8076023c0638065080e10241ff808d00c6145400285130eee18c41ac8193031e065c01286e314a600e402c95350d3648842108e3100da08e42c880eb258501b6353805108e22a04714806c811f019401d840907fe018c00287770c620d6437196630f5638c407592c3007100ee046806500c614542898197007502360328515296101961a9922700c7000c19786fd004a01940318776810f13bc01c40638e36018c043808d011e17dc04c809117ad026627581530312037a047c5f7013213ac06f887910e221ec39e881d26be1cec34b84eb004a1a6c2fb824512e225b401c8141084206c42248b87011e149c30e8185015a1be43a785a5027102660128c91012316ec01c408d880600e2031c0630a320d8c012803900b217e421084ef0eee037c571887126be0ec41f593a717cd018e1b1871b0eee14541d880050d86112c24e8025122211dc01c805900c6139c1ef8bf2810f021c0d3408b8116141a043c02500b20234045808701210236012832f10b60234048c71b0bd5023601c802500b21a6c6a5887126be21e440e85191c3a4e9c2e183b107d5021e043887b0e7600e4012805909de1084c43408b95120ce45d94087804a00e4a548058807700ec0069223032637040b292250a3611b418292208077145c3bb8003004a00e42018058804f145c3898631004a14f4c37814b0e16338c00180270bd61a4c0584027801a145c3898777004a14f40a58389094e009cbe9803909de0162013c003004a) (ReplayFast.packedGroup 6 0x22f400480db01ce0214061833900c61ad49de830905b9002600181cf00665af443b88190b1613ac0ce8371117a1a7c2a9812300c61294184800902490136010869f0d56162ca71869505c200e4026805b27761abc34f85fd074a1cbc4318371255a6034239405b994a2b844528c50809b1a7c355858b09da352c0ce887106e24a2c239850301aa00ca024c37102450086001826704ca162c032827d033a0dc405b801185e202ec091400f88e2027c2364005809202bc01080b3000a116c05580390006006405c8011015a15340e78032800b02c401080b3017e003c06080ef000a4aa4055404980060084059801d017e003c11681cf083600cc253806908b60012010c003001e008416980ae8043000c00782030042162c02493f08043008400880ad044a08a405c801901610086001803900b6013400880ad0182073c5818033015601bc310802080df000c0e78033002202b4303854701824a4c41b93c10041016e1e48b030155013636f810708b602c2024c003002202b400780390c0e0dc400e82030182086c0e78b03034200cc08380ab0102106c1e483e50fd2174c010c0b900321f040584011814e0d54007c003018203e4008820b003a003c05f869d007217fc053825b28b6070402485e50462008408e80b90612552c1788951035a02bc2c788292ec10126001801d0022082c053945b01f200e405f800f04da06b402280af035e0c2497b954b0d1e0b2a022c003041a0074105945b05ae1d2c97b954b0d1e0452010c0c1002200f405882d9017e003c07c8231046602e437b97f1015d003e0018021039e003c0194021807a004605680c1004200cc022804d00220122026c045015a029c010803301825164024c4fd016200e43e080aa808b000c05680a701f202fc34e802101821ad4300804525ee0124031877f05e2117c25286d5035a4be41b882c90aba02bc418858f2f8d011605f80c10d5601c402280b0809301c405886ab018256bca4680ab033602ca022c5450d6a1a7418486df05b201143dd835902de052c468404590324e5421e93668043000c0e7401faf5e190a00bc429274e032a008c34f0055000e3bb801f004200440018039008a020c024801700b6220c95698530bda0292024c03900320124c2981bd00ca186cb1188872ee22ee2024d7dd10e1000e00180450042020c00f80110eee588c44192ad0e6e0064024404587660082008c02107660084008805b11064ab4c2984e7008a020c1a8804d032e4aa41ea8083032e00440228021003e016c44192ad30a6139c0b882a90bee221c40e86a106a20d5c18782050a5e0e2436587768093033401c4011803e0084041805b11064ab439b985300920084214801100062afa008c0650022069a024c4e1007209340394011803e186c01084290022005c4a68065161d011600f861b004217dc041805b110e22144419311103a206495698530eee1abc05e808f007a00e412680490ad61904048804500dd012601085f7003e016c443881d11064ab4c2987770092186c05e808f0072093401e93110106024402280788093186c31f85a506e901160248045050a08ac95489768123007c0108039049a019401e80830122005c47a4091a55225ca03cc021003e016c44192ad30a602f40478039083e0f5c443881d030a00f439b87770d5e221440c8083032e14642a880d30e8a1f1403c863b012101e600f80210bee020c0cb8e3f00f20cea069c0e90c76034a074c37502761782069c0f1228102f600f802100b61ddc35788851032221c40e93110f1e186c2fb8083032e14643cd82ab106a51e42fd82830c8207fc05e85a309ba45041a780d3227e1914b4440cd849a4aa442d406f8b4603c4037408f811e008402d8883255a1cdc3bb8003025e2a12048c375061203c41ae408f8042007c04184e10006023c545405bab86007e001801f003204cc041801f004205f4079834b013606f401c805b25520244067401f8106192c010817d0106007c27080cf01d221dc06640e98106007c27080cf007a026c02680e3069e0084079810101fa0d440be881901a621e406640d381060aac27a86b50c3a00842fb86d9032e1464988881d106a17ec32081d501a613748a340cd9a9600e200fc1330042020c0d380e300721a6c30e822b003e4aa4067401f82a6007a010c0210006029a010c02100060482052c1bd0cdd01be2d281970a320abc31d855122c614c48b4402581d20cda010c0a5052a00840018500804300e401e80190eee588c44386af0106029430d81970bf20f2400180250042233c0b740258cce052403787ea8043000c01e8083014a065c27f84d9000617e401e80190eee1abc010802510150086001803d0032009400c87770b4a17e4b11888510321abc041804d06a2065c28c8021019a1b843fb87ed252e137471f40cd80321ddc0019623110a206444386af010601341a8861b0db6065c28c80d30fa102962818082812b022c25381a680f360e4b11406b841608c48b9806c801b0194006801d041604c422686e5007200cc27784e703260fc40b181ef007e0ab416a834d2af60bec07880a10222088c11996130e82047c1f183db2fd900360198131089a00e427784e70bf2108404a800d128e0d6c1f88e6b0b16185c35380a480cb019401e819080cb01ac019803d0072020406684e909de))) (q (ReplayFast.packedGroup 6 0x133c04985e701ba086410b8589006e004c01681cd0ac608542e08127002f07f40ef820705721074130916c8027000c00e800106a6037404f803d0416003c1a7803303520b2c2b786a908ca16e41cd8042801f000c000834f06a6002400e86ab2a96516497b82f100621a3c34482e3001e040c0958013041608c416540138006087c0fb8975003e015c345400f801200c407240018012004c000800f007e56bc072400f8006002400e835d001a1aac004810b02de05d41528437012e275c0d587e08003004c004800106b209d4085800d89fa0392002c1a70d3600240198bb32c0e2ed2000c0130012039409880030012004c00e835d02ca00e410d8ce3000201d4002803f0056009c34c86a70fde00ac01981a70242003c27784f28003000c0028009003a0d7401f8193002603941e7802b19c600340b2941102ba009c23686a71b66076413281f100021e4c1108242801b002400988ad01c90016004801301ca22b4001801d06ba064c10580130012338c10480a10056039401f94b102ca058c14395c5000a48148f5925100f612c418f813b057900160048033010e003400240138006002400e802b002e004c00c835d2962019c0b28163027a0d3421a925702b2066200cc003002600ac00b820b00120d64af8804b01ae09d4c3694110042042a009c003003a004c00c802906b90066004803f0045004e001802b002e082c00e825b0046000c004801d007e0a94009835d00320322011c0030056005c00481030416007412d8123004607041d7835d06f61e4a011c003041600241ac804b01ae042c023802182ce52ea00dc17d27c90066001820b0586053c02f8d00802f000c00e801706ba0024a5880670006007400b835d001200fc0c3814b02ca489c9b692f701160424b7d8300802f000c004801d06b2006400b82a50daa051c05d873312ce0c5a00bc003002e00a40048033244e02549294019abe2081200bc359004600ca007c09d01e60d2c04d40099606003c015834f0b26003c015834f28b200240028033007252a4438935f10f2005c01e8019019e1c1c0a5959d2fe2026c0e480a2802f00ac1a7801928b2038a007c0390012003c06780030012003c0738033000a006c043820b003a071c03e80170462340402281ad181e031a00bc003001e002400e801b038e01f4105945b000a00cc07394a910e24d7c0618087002e0dccbf880c6801f000c00480050c0600cc00d8087003a003c9d3881510f6037c0e38060801f000c0198009000a342443193df0036021c07594a910f220c439e800f01e2086c0108089083600ec04e402180060014075869b003a162c367809d061204b41ae400f8006082c002801d043e52ec68080a9016e06b43ca800f083601fc0a682a68037000c0048005003a00cc02080390c06006c68493df00420d4c1a780f10f4a218c07580e101a2036413b869b29520314012887910e21cf49af93eb0e0e19d40a581e5013a507c01d92f72a9607dc43f841b05364e6408b80548083001406180db01ce0514042401b8012001401984ef0036008407594a910e24d7c1e48d0927be208c43187070296000c002803301d652a443c873d10621a6c07d84ef003a112c04e804106e252b425292c08083000c0028603003a0fb4054825102d606b40c781930aba071403f403b8066342441184ef0a465c2c2528048804b00cc0c5842300750086002803310de4e9c02880988037001406180db01ce216404240098012006c01080390c0600cc277950709e63144570832519490086004801b006600e4012805b2a0e220c9568020804b000c00480390c060074012801b038e00cc0438231008a1d9ca8394a30d3e1f9a012c009006605f404380390c064f9c438928b105e541c2798c50801f000c01c86a70386013c25d800f06e20df4ab0805907cd006e004801900b6220c956802b069e00cca2c817d27ce00e2004c009022600ac1a794590a010026019801111064cb4004814b0e0e00e2004c003006601a4296806f00ca004444383d9007201c403180410222006c9a082d329fe009497c80090241006e01c80630c0e00cc0088883265a4fac3838151088a111c39c8785110e047c18d8223044e1cac3e2801b024201dc178833d06b20d3ca058e468037000c00e92db073e006c1a994f080e3000c00e820b00e208c4680807325b60b0c1a7812125ee552c347945b059501ce001820b1a0208c410d86c526820b4c0f580452c2501c6001820b003a0444038811f26825fc4ae281a504d901c63c68a472ec204842c594cd004901be034802b007a0d3ca2c803909fe006402087d080d301a401940658fb200cc032806989d200e2032c0330a5a1f6c00c803d0dc206cc020803880b720bc02d4025800a00943df4063878e0012030c0332d7a52a407640218006007401994a909de180c27d802101be071c6aa405b8066035462889c51651016620d814e809b000c15d8061056d00ee27780590a4e03ac7328820806313f401883be802300144178010804332945708a4d16dd004600295110cbd0026001800903820bc41438315016e05fc00840098006002445e81cf0066154c03194e3069e00e4010803b0cbd008600180390bfe1a3c18480050492162c357869d06461cbc311861f06e2044408f8123053601d40a181d68013154c2c58021009a) (q (ReplayFast.packedGroup 4 0x4490091e72462411c85e8207083a1942008c00900660054084885b1aee022a005c003000e00240078001069e0d4c12e82650016004c0b5935b025203fc00881b9099e3a9471283010232022a008c003003a0bac62c97930b7e289c4d883a90b61002e001837104ca097420d80070012003c000834f06a6007401c801302ea05ac28684e709fa118c9ad8011001603fc01a80530372133cbd78e891d4a383407b81a7025e094c35b401380060c84a9a8bcd1635001e0018033001e000400e820b007a03c401c821f1a0252ec11880a9000e0414036806b039a4b6c353822d05ca106c02e83710022021c274811280230f9c3f1873d251621e400d8010800f000c1058001007a03c4a5d80b70462340413b8353007209140198009001e0d3c00e8299000e13c4009868301ea133c04985e7021e09ac06e822d042e049c0e68b35006e0b34a4b80168027000c000803d01e2082c11894bb016a13c414c8d01043e09dc1228009001e0d3c1a9801d00265ee40b08167059a04a40fe80f70216013436a879f039a1d7c349810d1c19004e0018033000e0914000834f06a60074009811b1d12394c74c8d2b04ca0fec0178ed907463b0a009c00300020d4c0b78033000e082c01e80f1297602dc14c82311a02087c13b8039048a003c1a7801d0566) (ReplayFast.packedGroup 2 0xc0e78009000a0034001800900020d4c08582a5000a039404688f8800b003c003800b002a04240d3812f02424fcc002400b8022002c0038033001200041a988b322be525ca9a8fb68023000c0198009003a00041a9800b01ba001c007834f02ea05ac27e935b0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39750 : (runProg 6 (evenMask 217) (s39750,get4 s39750 0) p39750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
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
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h26 h31 h47 h64 h74 h78 h91 h94 h96 h102 h103 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39750 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R Z7066 u74 74),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),Z4649,(R (R Z7694 u47 47) u94 94),(R u4 Z982 4)⟩,⟨(R u103 Z2013 103),(R (R Z5405 u26 26) u124 124),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2760 53),(R (R Z6130 u74 74) u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3881,(R Z7199 u47 47),(R u68 Z170 68)⟩,⟨(R Z1153 u31 31),Z5071,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2214 u47 47),(R Z5524 u102 102),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2934 121),(R Z6454 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4267 u26 26) u102 102),Z7338,(R u65 Z424 65)⟩,⟨(R Z1363 u31 31),Z5186,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u106 Z2386 106),(R Z5696 u102 102),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z6746 u74 74),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4402,(R Z7476 u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R Z1761 u102 102),Z5298,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2660,Z5848,Z2660,Z2660⟩,⟨Z3489,Z6935,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3758,(R Z7095 u74 74),(R u65 Z25 65)⟩,⟨Z1018,Z4671,(R (R Z7735 u31 31) u94 94),Z1018⟩,⟨Z2044,(R Z5426 u91 91),Z2044,Z2044⟩,⟨(R u53 Z2819 53),Z6214,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4143 u102 102),(R Z7229 u31 31),(R u65 Z214 65)⟩,⟨Z1178,(R Z5094 u91 91),Z1178,Z1178⟩,⟨Z2240,Z5561,Z2240,Z2240⟩,⟨(R u121 Z2977 121),(R Z6546 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4295 u26 26),Z7399,(R Z543 u91 91)⟩,⟨(R Z1470 u31 31),(R Z5206 u26 26),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2472,Z5796,Z2472,Z2472⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6791,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4482 u102 102),(R (R Z7522 u31 31) u94 94),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),(R (R (R Z5315 u26 26) u91 91) u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2681,Z5864,Z2681,Z2681⟩,⟨Z3548,Z6976,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3801,(R (R Z7131 u74 74) u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),Z4693,(R (R Z7773 u31 31) u47 47),(R u117 Z1069 117)⟩,⟨(R u57 Z2097 57),(R Z5476 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2883 u64 64),Z6302,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4178 u124 124),(R Z7257 u31 31),(R Z304 u39 39)⟩,⟨(R u96 Z1210 96),(R Z5130 u102 102),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2293 u124 124),Z5577,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z3036 121),Z6634,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4334 u91 91),(R Z7425 u31 31),(R u68 Z581 68)⟩,⟨(R u96 Z1581 96),Z5230,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u128 Z2500 128),(R Z5815 u124 124),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3351,(R (R Z6853 u31 31) u47 47),Z3351,Z3351⟩⟩,⟨⟨Z901,Z4590,(R Z7595 u94 94),Z901⟩,⟨(R u68 Z1863 68),(R Z5338 u26 26),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),Z5986,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3596,(R Z7005 u31 31),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3858,Z7176,(R u4 Z153 4)⟩,⟨Z1108,Z4715,Z7806,Z1108⟩,⟨(R u106 Z2167 106),(R Z5494 u91 91),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u128 Z2905 128),Z6370,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z361 68),Z4233,(R Z7287 u47 47),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R Z5169 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2345,(R Z5679 u102 102),Z2345,Z2345⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6717,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4366 u91 91),(R Z7451 u94 94),(R Z651 u79 79)⟩,⟨(R u1 Z1663 1),Z5280,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2599,Z5831,Z2599,Z2599⟩,⟨Z3417,Z6904,Z3417,Z3417⟩⟩,⟨⟨Z935,Z4626,Z7641,Z935⟩,⟨Z1939,(R Z5389 u26 26),Z1939,Z1939⟩,⟨(R u117 Z2743 117),Z6054,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3651,(R Z7037 u74 74),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3729,(R Z7071 u74 74),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),Z4654,(R Z7703 u31 31),(R u4 Z989 4)⟩,⟨(R u103 Z2021 103),(R (R Z5409 u26 26) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2780 117),(R Z6146 u74 74),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3885,Z7213,(R u68 Z174 68)⟩,⟨Z1158,(R Z5079 u26 26),Z1158,Z1158⟩,⟨Z2222,(R Z5528 u102 102),Z2222,Z2222⟩,⟨(R u121 Z2938 121),(R Z6484 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4281 u26 26),Z7351,(R u65 Z431 65)⟩,⟨Z1394,(R Z5190 u124 124),Z1394,Z1394⟩,⟨(R u103 Z2429 103),(R (R Z5702 u102 102) u124 124),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u128 Z3242 128),(R Z6755 u31 31),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4410 u124 124),(R Z7483 u47 47),(R u15 Z765 15)⟩,⟨(R Z1787 u39 39),Z5302,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2665,Z5852,Z2665,Z2665⟩,⟨Z3496,Z6942,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R (R Z7109 u31 31) u74 74),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),Z4676,(R (R Z7739 u31 31) u94 94),(R u53 Z1032 53)⟩,⟨Z2050,(R (R Z5445 u91 91) u102 102),Z2050,Z2050⟩,⟨(R u117 Z2836 117),Z6234,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z228,Z4159,Z7234,Z228⟩,⟨Z1182,(R Z5098 u91 91),Z1182,Z1182⟩,⟨Z2250,Z5565,Z2250,Z2250⟩,⟨(R u121 Z2981 121),(R Z6570 u31 31),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4304 u26 26) u124 124),Z7405,(R u4 Z548 4)⟩,⟨Z1485,(R Z5214 u91 91),Z1485,Z1485⟩,⟨(R (R Z2479 u47 47) u64 64),Z5800,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3319,(R Z6809 u31 31),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z854 65),(R Z4491 u102 102),(R (R Z7536 u31 31) u47 47),(R u65 Z854 65)⟩,⟨(R u4 Z1834 4),(R (R Z5323 u26 26) u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2693,Z5868,Z2693,Z2693⟩,⟨Z3577,Z6980,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3823,(R (R Z7135 u74 74) u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1078,(R Z4699 u124 124),(R Z7782 u31 31),Z1078⟩,⟨(R Z2105 u42 42),(R Z5480 u91 91),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2891,Z6318,Z2891,Z2891⟩⟩,⟨⟨(R Z328 u79 79),Z4186,(R (R Z7262 u31 31) u47 47),(R Z328 u79 79)⟩,⟨(R u96 Z1217 96),(R (R Z5135 u102 102) u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2313,(R Z5581 u124 124),Z2313,Z2313⟩,⟨Z3068,(R Z6662 u47 47),Z3068,Z3068⟩⟩,⟨⟨(R Z595 u74 74),(R Z4344 u91 91),(R Z7431 u47 47),(R Z595 u74 74)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5234,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5819,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3357,Z6876,Z3357,Z3357⟩⟩,⟨⟨Z911,Z4597,(R Z7603 u31 31),Z911⟩,⟨(R u53 Z1879 53),(R (R Z5356 u26 26) u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),Z6002,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3603,(R Z7013 u47 47),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3862,Z7182,(R u4 Z157 4)⟩,⟨Z1121,Z4720,Z7819,Z1121⟩,⟨(R u106 Z2179 106),(R Z5498 u91 91),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2917 57),Z6394,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4240,Z7296,(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),Z5173,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2350,(R (R Z5684 u102 102) u124 124),Z2350,Z2350⟩,⟨Z3158,(R Z6722 u31 31),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z693 78),(R Z4375 u102 102),(R (R Z7458 u31 31) u47 47),(R u78 Z693 78)⟩,⟨(R u65 Z1692 65),Z5285,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,(R Z5835 u124 124),Z2607,Z2607⟩,⟨Z3441,Z6910,Z3441,Z3441⟩⟩,⟨⟨Z947,Z4633,(R Z7654 u31 31),Z947⟩,⟨Z1947,(R Z5393 u26 26),Z1947,Z1947⟩,⟨(R u117 Z2748 117),Z6074,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3677,(R Z7041 u74 74),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R Z7076 u74 74),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R Z4661 u124 124),Z7721,(R u68 Z1004 68)⟩,⟨(R u103 Z2025 103),(R Z5413 u26 26),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2786 117),Z6170,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3954,(R Z7218 u31 31),(R u1 Z186 1)⟩,⟨Z1163,(R Z5083 u26 26),Z1163,Z1163⟩,⟨Z2226,Z5551,Z2226,Z2226⟩,⟨(R u121 Z2942 121),Z6502,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z4285 u26 26),(R Z7364 u31 31),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5194 u26 26),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2439,(R (R Z5706 u102 102) u124 124),Z2439,Z2439⟩,⟨(R u128 Z3246 128),Z6767,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u78 Z797 78),Z4415,(R Z7498 u47 47),(R u78 Z797 78)⟩,⟨(R u103 Z1802 103),Z5306,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2669,Z5856,Z2669,Z2669⟩,⟨Z3534,(R Z6950 u31 31),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R Z7114 u74 74),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),(R Z4682 u124 124),(R (R Z7756 u47 47) u94 94),(R u117 Z1053 117)⟩,⟨(R u103 Z2061 103),(R (R Z5449 u91 91) u102 102),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6262,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4166,Z7242,(R Z254 u14 14)⟩,⟨Z1195,(R Z5103 u102 102),Z1195,Z1195⟩,⟨(R Z2265 u42 42),(R Z5569 u124 124),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z3001 57),(R (R Z6592 u31 31) u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4308 u26 26),Z7412,(R u4 Z557 4)⟩,⟨(R Z1496 u94 94),(R (R Z5219 u91 91) u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u128 Z2488 128),(R Z5804 u124 124),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3326,Z6823,Z3326,Z3326⟩⟩,⟨⟨(R Z885 u26 26),(R Z4499 u102 102),Z7567,(R Z885 u26 26)⟩,⟨(R u68 Z1848 68),(R (R Z5328 u26 26) u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2705,(R Z5872 u124 124),Z2705,Z2705⟩,⟨Z3583,(R Z6989 u47 47),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3829,(R (R Z7149 u47 47) u74 74),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,Z4704,(R Z7787 u31 31),Z1088⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5485 u91 91) u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2897,(R Z6338 u47 47),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z340 4),(R Z4194 u91 91),(R Z7275 u47 47),(R u4 Z340 4)⟩,⟨(R u96 Z1226 96),Z5159,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2320,(R Z5585 u124 124),Z2320,Z2320⟩,⟨(R Z3075 u64 64),(R Z6680 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4354 u91 91),Z7439,(R u15 Z614 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5252 u102 102),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5823,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3376,(R Z6889 u74 74),Z3376,Z3376⟩⟩,⟨⟨Z916,Z4604,(R Z7620 u47 47),Z916⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R (R Z5360 u26 26) u102 102) u124 124),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2735 53),(R Z6018 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3632,Z7023,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3873,Z7189,(R u68 Z162 68)⟩,⟨(R Z1126 u94 94),(R Z4728 u124 124),(R Z7837 u47 47),(R Z1126 u94 94)⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z5502 u91 91),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u57 Z2926 57),(R Z6414 u31 31),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4250,Z7305,(R u68 Z378 68)⟩,⟨(R (R Z1335 u74 74) u94 94),Z5177,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z5688 u102 102),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R Z3181 u64 64),Z6729,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4387,(R Z7465 u47 47),(R (R u78 Z702 78) u94 94)⟩,⟨Z1712,Z5290,Z1712,Z1712⟩,⟨Z2613,Z5839,Z2613,Z2613⟩,⟨Z3467,Z6915,Z3467,Z3467⟩⟩,⟨⟨(R Z967 u91 91),(R Z4638 u124 124),(R Z7675 u47 47),(R Z967 u91 91)⟩,⟨(R u103 Z2004 103),(R Z5397 u26 26),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2752 117),(R Z6092 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3692,(R Z7047 u74 74),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3743,(R Z7084 u74 74),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),Z4666,Z7728,(R u68 Z1012 68)⟩,⟨(R u103 Z2029 103),(R Z5417 u26 26),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2807 53),Z6202,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4127 u26 26),Z7222,(R u65 Z207 65)⟩,⟨Z1172,(R Z5087 u26 26),Z1172,Z1172⟩,⟨Z2236,(R Z5556 u124 124),Z2236,Z2236⟩,⟨Z2946,(R Z6524 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z512 15),(R Z4290 u26 26),(R Z7368 u31 31),(R u15 Z512 15)⟩,⟨Z1447,(R Z5201 u26 26),Z1447,Z1447⟩,⟨Z2454,Z5792,Z2454,Z2454⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6784 u31 31),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z811,Z4419,Z7507,Z811⟩,⟨Z1815,(R Z5310 u124 124),Z1815,Z1815⟩,⟨Z2677,(R Z5860 u124 124),Z2677,Z2677⟩,⟨Z3540,(R Z6968 u47 47),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R Z7123 u74 74),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),Z4686,(R Z7761 u94 94),(R u117 Z1062 117)⟩,⟨(R u103 Z2066 103),(R (R Z5453 u91 91) u102 102),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2866,Z6286,Z2866,Z2866⟩⟩,⟨⟨(R Z277 u102 102),Z4170,(R (R Z7248 u31 31) u94 94),(R Z277 u102 102)⟩,⟨Z1205,Z5111,Z1205,Z1205⟩,⟨(R u106 Z2270 106),Z5573,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3011 57),Z6610,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4312 u26 26),Z7418,(R u4 Z564 4)⟩,⟨Z1509,Z5226,Z1509,Z1509⟩,⟨(R u128 Z2496 128),(R Z5811 u124 124),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3335,(R (R Z6839 u31 31) u94 94),Z3335,Z3335⟩⟩,⟨⟨Z891,(R Z4506 u102 102),(R Z7585 u47 47),Z891⟩,⟨(R u68 Z1857 68),(R Z5334 u26 26),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2716 u124 124),Z5970,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3591,(R Z7001 u31 31),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3835,(R Z7165 u74 74),(R u4 Z145 4)⟩,⟨Z1099,(R Z4710 u124 124),(R Z7792 u31 31),Z1099⟩,⟨(R u121 Z2126 121),(R Z5490 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2901,Z6354,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z347 4),Z4220,(R Z7280 u47 47),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),Z5163,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,(R Z5674 u102 102),Z2334,Z2334⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6704 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4361 u91 91),(R Z7447 u94 94),(R u78 Z632 78)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5256 u102 102),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2582,Z5827,Z2582,Z2582⟩,⟨Z3385,(R (R Z6898 u47 47) u74 74),Z3385,Z3385⟩⟩,⟨⟨Z926,(R Z4612 u124 124),(R Z7633 u94 94),Z926⟩,⟨Z1929,(R Z5383 u26 26),Z1929,Z1929⟩,⟨(R u117 Z2739 117),Z6038,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3641,Z7029,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3877,Z7194,(R u68 Z166 68)⟩,⟨Z1135,(R Z5058 u91 91),(R Z7849 u47 47),Z1135⟩,⟨Z2191,(R (R Z5506 u91 91) u124 124),Z2191,Z2191⟩,⟨(R u121 Z2930 121),Z6430,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4258 u26 26),Z7330,(R u1 Z389 1)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5181,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u78 Z2378 78),(R Z5692 u102 102),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u128 Z3198 128),(R Z6736 u74 74),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4394,Z7470,(R u15 Z707 15)⟩,⟨(R Z1738 u42 42),Z5294,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2639,Z5843,Z2639,Z2639⟩,⟨Z3472,Z6924,Z3472,Z3472⟩⟩,⟨⟨(R u4 Z973 4),Z4643,(R Z7682 u47 47),(R u4 Z973 4)⟩,⟨(R u103 Z2009 103),(R Z5401 u26 26),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2756 53),(R Z6114 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3703,(R Z7053 u74 74),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3724,(R Z7068 u74 74),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),Z4650,(R Z7699 u31 31),(R u4 Z984 4)⟩,⟨(R u103 Z2014 103),(R Z5406 u26 26),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2761 53),(R (R Z6134 u31 31) u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3882,Z7200,(R u68 Z171 68)⟩,⟨(R Z1154 u31 31),(R (R Z5073 u26 26) u91 91),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2215 u47 47),(R Z5525 u102 102),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2935 121),Z6462,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4268 u26 26) u102 102),(R Z7340 u47 47),(R u65 Z427 65)⟩,⟨(R Z1364 u31 31),(R Z5187 u124 124),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z5697 u102 102),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z6749,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4404,Z7477,(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1765,Z5299,Z1765,Z1765⟩,⟨Z2661,Z5849,Z2661,Z2661⟩,⟨Z3491,(R Z6937 u31 31),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,(R (R Z7104 u47 47) u74 74),(R u65 Z26 65)⟩,⟨Z1023,Z4672,(R (R Z7736 u31 31) u94 94),Z1023⟩,⟨Z2045,(R Z5427 u91 91),Z2045,Z2045⟩,⟨(R u53 Z2821 53),(R Z6222 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4144 u102 102),Z7230,(R u65 Z218 65)⟩,⟨Z1179,(R Z5095 u91 91),Z1179,Z1179⟩,⟨Z2241,Z5562,Z2241,Z2241⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z6558 u47 47) u94 94),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4296 u26 26),Z7400,(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1471 u31 31),(R Z5207 u26 26),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2475 u47 47) u64 64),Z5797,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z6797 u31 31),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4484 u102 102),(R Z7525 u94 94),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),(R (R Z5319 u26 26) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2683,Z5865,Z2683,Z2683⟩,⟨Z3550,Z6977,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3803,(R (R Z7132 u74 74) u94 94),Z88⟩,⟨Z1070,Z4694,(R Z7776 u31 31),Z1070⟩,⟨(R u57 Z2099 57),(R Z5477 u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2884 u64 64),Z6306,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z310,Z4181,(R Z7259 u31 31),Z310⟩,⟨Z1212,(R Z5131 u102 102),Z1212,Z1212⟩,⟨Z2295,(R Z5578 u124 124),Z2295,Z2295⟩,⟨(R u121 Z3037 121),(R Z6644 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4338 u91 91),Z7426,(R u68 Z589 68)⟩,⟨(R u96 Z1583 96),Z5231,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2502,Z5816,Z2502,Z2502⟩,⟨Z3352,(R Z6854 u31 31),Z3352,Z3352⟩⟩,⟨⟨Z903,Z4592,(R Z7599 u31 31),Z903⟩,⟨(R u68 Z1864 68),(R Z5339 u26 26),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),(R Z5990 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3599,(R (R Z7006 u31 31) u47 47),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3859,Z7177,(R u4 Z154 4)⟩,⟨Z1114,Z4716,Z7810,Z1114⟩,⟨(R u106 Z2173 106),(R Z5495 u91 91),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2908,Z6374,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z365 68),Z4234,Z7288,(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),Z5170,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2346,(R Z5680 u102 102),Z2346,Z2346⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6719,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4368 u91 91),(R Z7455 u31 31),(R u78 Z680 78)⟩,⟨(R u1 Z1668 1),Z5281,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2601,(R Z5832 u124 124),Z2601,Z2601⟩,⟨Z3418,Z6905,Z3418,Z3418⟩⟩,⟨⟨Z940,Z4628,(R (R Z7643 u31 31) u94 94),Z940⟩,⟨Z1944,(R Z5390 u26 26),Z1944,Z1944⟩,⟨(R u117 Z2744 117),Z6058,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3671,(R Z7038 u74 74),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3730,(R (R Z7072 u74 74) u94 94),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),Z4656,Z7712,(R u4 Z990 4)⟩,⟨(R u103 Z2022 103),(R Z5410 u26 26),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2781 117),(R Z6150 u74 74),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z175,Z3886,Z7215,Z175⟩,⟨Z1160,(R Z5080 u26 26),Z1160,Z1160⟩,⟨Z2223,(R (R Z5529 u102 102) u124 124),Z2223,Z2223⟩,⟨(R u121 Z2939 121),Z6486,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4282 u26 26),(R (R Z7353 u31 31) u94 94),(R Z436 u74 74)⟩,⟨Z1403,(R Z5191 u124 124),Z1403,Z1403⟩,⟨(R u103 Z2432 103),(R Z5703 u102 102),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u128 Z3243 128),Z6758,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4412 u124 124),Z7484,(R u15 Z767 15)⟩,⟨(R Z1788 u39 39),Z5303,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2666,Z5853,Z2666,Z2666⟩,⟨Z3498,(R Z6943 u47 47),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R Z7110 u74 74),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),Z4678,(R Z7746 u94 94),(R u53 Z1038 53)⟩,⟨(R Z2052 u39 39),(R (R Z5446 u91 91) u102 102),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2843 117),Z6250,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z244,Z4162,(R Z7235 u47 47),Z244⟩,⟨Z1186,(R (R Z5099 u91 91) u124 124),Z1186,Z1186⟩,⟨Z2252,Z5566,Z2252,Z2252⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6580 u31 31),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4305 u26 26),(R Z7408 u47 47),(R u4 Z551 4)⟩,⟨Z1487,(R Z5215 u91 91),Z1487,Z1487⟩,⟨Z2482,Z5801,Z2482,Z2482⟩,⟨Z3321,(R Z6815 u47 47),Z3321,Z3321⟩⟩,⟨⟨Z859,(R Z4493 u102 102),(R Z7537 u31 31),Z859⟩,⟨(R u4 Z1836 4),(R (R (R Z5324 u26 26) u91 91) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2698,(R Z5869 u124 124),Z2698,Z2698⟩,⟨Z3578,(R Z6983 u31 31),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3826,(R (R Z7139 u31 31) u74 74),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1081,(R Z4700 u124 124),(R Z7783 u31 31),Z1081⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5481 u91 91),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u128 Z2893 128),Z6322,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z334,Z4188,(R Z7263 u31 31),Z334⟩,⟨(R u96 Z1219 96),(R Z5136 u102 102),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2316 u47 47),Z5582,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3072,(R Z6664 u47 47),Z3072,Z3072⟩⟩,⟨⟨Z599,(R Z4346 u91 91),Z7432,Z599⟩,⟨(R u96 Z1637 96),(R Z5249 u102 102),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5820 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3359,(R Z6884 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z913,Z4598,(R Z7615 u47 47),Z913⟩,⟨(R u53 Z1881 53),(R (R Z5357 u26 26) u102 102),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2729 53),Z6006,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3604,Z7014,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3863,(R Z7185 u47 47),(R u4 Z158 4)⟩,⟨(R Z1123 u94 94),(R Z4722 u124 124),(R Z7820 u47 47),(R Z1123 u94 94)⟩,⟨(R u106 Z2183 106),(R Z5499 u91 91),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2918 57),Z6402,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4242 u124 124),(R Z7298 u31 31),(R u68 Z372 68)⟩,⟨(R Z1282 u91 91),Z5174,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2351,(R Z5685 u102 102),Z2351,Z2351⟩,⟨Z3178,Z6725,Z3178,Z3178⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R Z4376 u102 102),(R Z7459 u31 31),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u65 Z1698 65),Z5287,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R Z5836 u124 124),Z2608,Z2608⟩,⟨Z3462,Z6911,Z3462,Z3462⟩⟩,⟨⟨Z956,Z4634,(R Z7656 u31 31),Z956⟩,⟨Z1948,(R (R Z5394 u26 26) u124 124),Z1948,Z1948⟩,⟨(R u117 Z2749 117),Z6078,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3679,(R Z7042 u74 74),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,(R Z7077 u74 74),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),(R Z4662 u124 124),(R Z7724 u47 47),(R u68 Z1006 68)⟩,⟨(R u103 Z2026 103),(R Z5414 u26 26),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2788 117),Z6174,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3970,Z7219,(R u1 Z193 1)⟩,⟨Z1165,(R Z5084 u26 26),Z1165,Z1165⟩,⟨Z2232,Z5552,Z2232,Z2232⟩,⟨(R u121 Z2943 121),Z6506,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4286 u26 26),(R Z7365 u31 31),(R u15 Z499 15)⟩,⟨(R u96 Z1431 96),(R (R Z5196 u26 26) u102 102),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u103 Z2441 103),(R Z5707 u102 102),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u128 Z3247 128),(R Z6770 u31 31),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4416,Z7499,(R u96 (R u78 Z798 78) 96)⟩,⟨(R u103 Z1803 103),(R Z5307 u124 124),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2671,(R Z5857 u124 124),Z2671,Z2671⟩,⟨Z3536,(R Z6956 u47 47),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R (R Z7115 u47 47) u74 74),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),(R Z4683 u124 124),(R Z7757 u94 94),(R u117 Z1056 117)⟩,⟨(R u103 Z2062 103),(R (R Z5450 u91 91) u102 102),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2847 117),Z6270,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z256 78),Z4167,Z7243,(R u78 Z256 78)⟩,⟨Z1198,Z5108,Z1198,Z1198⟩,⟨(R Z2266 u42 42),Z5570,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3002 57),(R Z6594 u31 31),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4309 u26 26),(R Z7414 u31 31),(R u4 Z560 4)⟩,⟨(R Z1497 u94 94),(R Z5220 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u128 Z2490 128),Z5807,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3327,(R Z6826 u47 47),Z3327,Z3327⟩⟩,⟨⟨Z887,(R Z4500 u102 102),(R Z7568 u94 94),Z887⟩,⟨(R u68 Z1851 68),(R Z5331 u26 26),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2713 u124 124),Z5954,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3585,Z6990,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3830,(R Z7156 u74 74),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,Z4705,(R (R Z7788 u31 31) u47 47),Z1090⟩,⟨(R u121 Z2121 121),(R Z5486 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2898,(R Z6340 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z341 4),Z4198,Z7276,(R u4 Z341 4)⟩,⟨(R u96 Z1228 96),Z5160,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2321 u47 47),Z5586,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3076,Z6682,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z615 15),(R Z4355 u91 91),(R Z7441 u47 47),(R u15 Z615 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5253 u102 102),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2560,Z5824,Z2560,Z2560⟩,⟨Z3378,(R (R Z6891 u74 74) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z917,Z4606,Z7621,Z917⟩,⟨(R u117 Z1914 117),(R (R Z5361 u26 26) u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2736 53),(R Z6020 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3635,(R Z7024 u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3874,Z7190,(R u68 Z163 68)⟩,⟨(R Z1127 u94 94),Z4730,Z7838,(R Z1127 u94 94)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R (R Z5503 u91 91) u124 124),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u57 Z2927 57),Z6418,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4252,Z7320,(R u68 Z379 68)⟩,⟨(R Z1336 u94 94),Z5178,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2373 u14 14) u42 42),(R Z5689 u102 102),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨(R Z3182 u64 64),(R Z6731 u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),Z4389,Z7466,(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨Z1718,Z5291,Z1718,Z1718⟩,⟨Z2623,(R Z5840 u124 124),Z2623,Z2623⟩,⟨Z3469,Z6920,Z3469,Z3469⟩⟩,⟨⟨(R Z968 u91 91),(R Z4640 u124 124),Z7676,(R Z968 u91 91)⟩,⟨(R u103 Z2005 103),(R Z5398 u26 26),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2753,Z6094,Z2753,Z2753⟩,⟨Z3696,(R Z7048 u74 74),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R Z7087 u74 74),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),Z4668,(R Z7730 u47 47),(R u68 Z1013 68)⟩,⟨Z2030,(R (R Z5419 u91 91) u102 102),Z2030,Z2030⟩,⟨(R u53 Z2808 53),Z6206,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4130 u91 91),(R Z7224 u47 47),(R u65 Z208 65)⟩,⟨Z1173,(R Z5088 u91 91),Z1173,Z1173⟩,⟨Z2237,Z5557,Z2237,Z2237⟩,⟨(R u57 Z2947 57),Z6526,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z517,(R Z4291 u26 26),Z7383,Z517⟩,⟨Z1453,(R Z5202 u26 26),Z1453,Z1453⟩,⟨Z2465,(R Z5793 u124 124),Z2465,Z2465⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6785,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4420,(R Z7509 u47 47),(R u1 Z814 1)⟩,⟨Z1818,(R Z5311 u124 124),Z1818,Z1818⟩,⟨Z2678,(R Z5861 u124 124),Z2678,Z2678⟩,⟨Z3543,Z6969,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R (R Z7125 u47 47) u74 74),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),Z4688,(R (R Z7763 u47 47) u94 94),(R u117 Z1064 117)⟩,⟨(R Z2082 u102 102),(R Z5473 u91 91),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2878,Z6294,Z2878,Z2878⟩⟩,⟨⟨Z281,Z4172,(R Z7251 u94 94),Z281⟩,⟨(R Z1206 u32 32),Z5113,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u106 Z2272 106),(R Z5574 u124 124),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3012 57),(R Z6618 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4314 u91 91),(R Z7420 u47 47),(R u4 Z566 4)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),Z5227,(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨(R u128 Z2497 128),Z5812,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3337,(R Z6842 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z895,(R Z4508 u102 102),Z7586,Z895⟩,⟨(R u68 Z1859 68),(R Z5335 u26 26),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2717 u124 124),Z5974,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3593,(R Z7002 u31 31),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3837,(R Z7168 u74 74),(R u4 Z146 4)⟩,⟨Z1101,(R Z4712 u124 124),(R (R Z7794 u31 31) u47 47),Z1101⟩,⟨(R u121 Z2128 121),(R (R Z5491 u91 91) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2902 128),Z6358,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4224,Z7281,(R u4 Z351 4)⟩,⟨(R u57 Z1251 57),Z5165,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2336,(R Z5676 u102 102),Z2336,Z2336⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6713 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4362 u91 91),(R Z7448 u94 94),(R u78 Z633 78)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5257 u102 102),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2583,Z5828,Z2583,Z2583⟩,⟨Z3412,(R Z6899 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z928,Z4616,Z7637,Z928⟩,⟨Z1933,(R Z5386 u26 26),Z1933,Z1933⟩,⟨(R u117 Z2740 117),Z6042,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3642,(R Z7031 u47 47),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3878,Z7196,(R u68 Z167 68)⟩,⟨Z1141,Z5059,Z1141,Z1141⟩,⟨Z2198,(R (R Z5507 u91 91) u124 124),Z2198,Z2198⟩,⟨(R u121 Z2931 121),(R Z6440 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4259 u26 26),Z7332,(R u1 Z392 1)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5182,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u106 Z2380 106),(R Z5693 u102 102),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3209 u94 94),(R Z6740 u74 74),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u15 Z710 15),Z4395,(R Z7471 u47 47),(R u15 Z710 15)⟩,⟨(R u106 Z1740 106),(R Z5295 u124 124),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2647,(R Z5844 u124 124),Z2647,Z2647⟩,⟨Z3479,(R Z6929 u47 47),Z3479,Z3479⟩⟩,⟨⟨(R u4 Z976 4),Z4644,(R Z7685 u47 47),(R u4 Z976 4)⟩,⟨(R u103 Z2010 103),(R Z5402 u26 26),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2757 53),(R Z6118 u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3706,(R Z7056 u74 74),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3726,(R Z7069 u74 74),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),Z4652,(R Z7701 u31 31),(R u4 Z986 4)⟩,⟨(R u103 Z2016 103),(R Z5407 u26 26),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2762 53),(R Z6138 u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3883,(R Z7206 u31 31),(R u68 Z172 68)⟩,⟨(R Z1155 u31 31),(R Z5074 u26 26),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2220,(R Z5526 u102 102),Z2220,Z2220⟩,⟨(R u121 Z2936 121),Z6470,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4278 u26 26),Z7347,(R u65 Z428 65)⟩,⟨(R Z1366 u31 31),Z5188,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u78 Z2390 78),(R Z5698 u102 102),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z6751,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z4406,(R Z7480 u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨Z1773,(R Z5300 u124 124),Z1773,Z1773⟩,⟨Z2662,(R Z5850 u124 124),Z2662,Z2662⟩,⟨Z3493,Z6939,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3761,(R Z7105 u74 74),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),Z4673,(R (R Z7737 u31 31) u94 94),(R u53 Z1027 53)⟩,⟨Z2046,(R Z5429 u91 91),Z2046,Z2046⟩,⟨(R u117 Z2833 117),(R Z6224 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4154,Z7232,(R u65 Z219 65)⟩,⟨Z1180,(R Z5096 u91 91),Z1180,Z1180⟩,⟨Z2242,(R Z5563 u124 124),Z2242,Z2242⟩,⟨(R u121 Z2979 121),(R (R Z6560 u47 47) u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4298 u26 26),(R Z7402 u31 31),(R (R Z545 u79 79) u91 91)⟩,⟨Z1472,(R (R Z5210 u91 91) u102 102),Z1472,Z1472⟩,⟨(R (R Z2477 u47 47) u64 64),Z5798,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z6800,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4488 u102 102),(R (R Z7528 u47 47) u94 94),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),(R (R Z5320 u26 26) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2684,(R Z5866 u124 124),Z2684,Z2684⟩,⟨Z3574,Z6978,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3806,(R (R Z7133 u74 74) u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,Z4696,(R Z7777 u31 31),Z1076⟩,⟨(R u57 Z2100 57),(R (R Z5478 u91 91) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2885 u64 64),(R Z6310 u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u103 Z317 103),Z4182,(R Z7260 u31 31),(R u103 Z317 103)⟩,⟨(R u96 Z1213 96),(R Z5132 u102 102),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2300,Z5579,Z2300,Z2300⟩,⟨(R u121 Z3039 121),Z6646,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4340 u91 91),Z7428,(R u68 Z590 68)⟩,⟨(R u96 Z1588 96),(R Z5232 u124 124),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5817,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,Z6857,Z3353,Z3353⟩⟩,⟨⟨Z905,Z4594,(R Z7601 u31 31),Z905⟩,⟨Z1871,(R (R Z5354 u26 26) u102 102),Z1871,Z1871⟩,⟨(R u53 Z2725 53),(R Z5994 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3601,(R Z7007 u31 31),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3860,(R Z7179 u31 31),(R u4 Z155 4)⟩,⟨Z1115,Z4717,(R Z7815 u47 47),Z1115⟩,⟨(R u106 Z2174 106),(R (R Z5496 u91 91) u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2914 57),Z6378,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4236,(R Z7290 u47 47),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),Z5171,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2347,(R Z5681 u102 102),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6720,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4373 u102 102),(R Z7456 u31 31),(R u78 Z682 78)⟩,⟨(R u1 Z1677 1),(R Z5282 u124 124),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2602,Z5833,Z2602,Z2602⟩,⟨Z3420,Z6906,Z3420,Z3420⟩⟩,⟨⟨Z941,Z4629,(R Z7648 u94 94),Z941⟩,⟨Z1945,(R Z5391 u26 26),Z1945,Z1945⟩,⟨(R u117 Z2745 117),(R Z6062 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3674,(R Z7039 u74 74),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R (R Z7073 u31 31) u74 74),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),Z4658,(R Z7715 u47 47),(R u68 Z999 68)⟩,⟨(R u103 Z2023 103),(R Z5411 u26 26),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2783 117),(R (R Z6160 u47 47) u74 74),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3938,Z7216,(R u1 Z176 1)⟩,⟨Z1161,(R Z5081 u26 26),Z1161,Z1161⟩,⟨Z2224,(R Z5530 u102 102),Z2224,Z2224⟩,⟨(R u121 Z2940 121),(R Z6494 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4283 u26 26),(R (R Z7359 u47 47) u94 94),(R (R Z462 u14 14) u42 42)⟩,⟨Z1404,Z5192,Z1404,Z1404⟩,⟨(R u103 Z2435 103),(R Z5704 u102 102),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u128 Z3244 128),(R Z6761 u47 47),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4413,(R Z7486 u47 47),(R (R Z784 u14 14) u32 32)⟩,⟨(R u103 Z1796 103),(R Z5304 u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2667,(R Z5854 u124 124),Z2667,Z2667⟩,⟨Z3505,Z6944,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R Z7112 u74 74),(R u65 Z31 65)⟩,⟨(R u53 Z1041 53),Z4679,(R Z7754 u94 94),(R u53 Z1041 53)⟩,⟨(R Z2053 u39 39),(R (R Z5447 u91 91) u102 102),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6254 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4164,Z7236,(R Z249 u14 14)⟩,⟨Z1189,(R Z5100 u91 91),Z1189,Z1189⟩,⟨Z2259,Z5567,Z2259,Z2259⟩,⟨Z2999,(R (R Z6589 u31 31) u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z554 4),(R Z4306 u26 26),Z7409,(R u4 Z554 4)⟩,⟨Z1490,(R Z5216 u91 91),Z1490,Z1490⟩,⟨(R u128 Z2483 128),Z5802,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3323,Z6816,Z3323,Z3323⟩⟩,⟨⟨Z864,(R Z4496 u102 102),(R Z7554 u47 47),Z864⟩,⟨(R u4 Z1837 4),(R (R Z5325 u26 26) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2699,(R Z5870 u124 124),Z2699,Z2699⟩,⟨Z3579,Z6984,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3827,(R (R (R Z7142 u31 31) u47 47) u74 74),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1084,Z4701,(R (R Z7784 u31 31) u47 47),Z1084⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5482 u91 91),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u128 Z2894 128),Z6326,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4190 u26 26),(R Z7269 u47 47),(R u4 Z335 4)⟩,⟨(R u96 Z1222 96),(R Z5137 u102 102),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2318 u47 47),Z5583,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3073 u64 64),Z6666,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4352 u91 91),(R Z7435 u31 31),(R u15 Z611 15)⟩,⟨(R u96 Z1638 96),(R Z5250 u102 102),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5821,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,(R Z6885 u74 74),Z3373,Z3373⟩⟩,⟨⟨Z914,Z4600,Z7616,Z914⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5358 u26 26) u102 102),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2731 53),Z6010,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3613,Z7018,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3866,Z7186,(R u68 Z160 68)⟩,⟨(R Z1124 u94 94),(R Z4724 u124 124),(R Z7834 u47 47),(R Z1124 u94 94)⟩,⟨(R u106 (R Z2184 u74 74) 106),(R (R Z5500 u91 91) u124 124),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u57 Z2921 57),Z6406,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4246,Z7303,(R u68 Z373 68)⟩,⟨Z1316,(R Z5175 u124 124),Z1316,Z1316⟩,⟨Z2356,(R Z5686 u102 102),Z2356,Z2356⟩,⟨(R Z3179 u64 64),Z6727,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z4385,Z7461,(R u78 (R Z700 u74 74) 78)⟩,⟨(R u65 Z1700 65),Z5288,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,Z5837,Z2610,Z2610⟩,⟨Z3463,Z6913,Z3463,Z3463⟩⟩,⟨⟨(R Z964 u91 91),Z4635,(R (R Z7657 u31 31) u47 47),(R Z964 u91 91)⟩,⟨Z1949,(R Z5395 u26 26),Z1949,Z1949⟩,⟨(R u117 Z2750 117),Z6082,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3690,(R (R Z7043 u74 74) u94 94),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,(R (R Z7079 u47 47) u74 74),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),(R Z4663 u124 124),Z7725,(R u68 Z1008 68)⟩,⟨(R u103 Z2027 103),(R (R Z5415 u26 26) u124 124),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2805 u102 102),Z6190,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z202 65),Z4122,Z7220,(R u65 Z202 65)⟩,⟨Z1167,(R (R Z5085 u26 26) u124 124),Z1167,Z1167⟩,⟨Z2233,Z5554,Z2233,Z2233⟩,⟨(R u121 Z2944 121),Z6510,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4288 u26 26),(R Z7366 u31 31),(R u15 Z500 15)⟩,⟨(R u96 Z1432 96),(R Z5199 u26 26),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u103 Z2444 103),Z5789,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3263,Z6779,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z799 78),Z4417,Z7501,(R u78 Z799 78)⟩,⟨Z1805,Z5308,Z1805,Z1805⟩,⟨Z2672,Z5858,Z2672,Z2672⟩,⟨Z3538,Z6957,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,(R Z7116 u74 74),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4684 u124 124),(R Z7759 u94 94),(R u117 Z1058 117)⟩,⟨(R u103 Z2064 103),(R (R (R Z5451 u91 91) u102 102) u124 124),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6274,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4168,(R Z7245 u47 47),(R u78 Z262 78)⟩,⟨(R Z1203 u32 32),Z5109,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2268 u42 42),Z5571,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3003 57),Z6602,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4310 u26 26),Z7416,(R u4 Z561 4)⟩,⟨(R Z1498 u94 94),(R Z5221 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u128 Z2492 128),(R Z5808 u124 124),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3331,Z6827,Z3331,Z3331⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4502 u102 102) u124 124),(R Z7575 u47 47),(R Z888 u26 26)⟩,⟨(R u68 Z1853 68),(R Z5332 u26 26),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2714 u124 124),(R Z5958 u74 74),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3586,(R (R Z6992 u31 31) u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3831,(R (R Z7160 u47 47) u74 74),(R u4 Z143 4)⟩,⟨Z1091,Z4706,(R Z7789 u31 31),Z1091⟩,⟨(R u121 Z2123 121),(R Z5487 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2899 128),Z6342,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4206 u102 102),Z7278,(R u4 Z345 4)⟩,⟨Z1231,Z5161,Z1231,Z1231⟩,⟨Z2322,(R Z5672 u102 102),Z2322,Z2322⟩,⟨(R Z3077 u64 64),(R Z6692 u47 47),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4358 u91 91) u124 124),Z7442,(R Z624 u14 14)⟩,⟨(R u96 Z1649 96),(R Z5254 u102 102),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2576,(R Z5825 u124 124),Z2576,Z2576⟩,⟨Z3380,(R (R Z6892 u31 31) u74 74),Z3380,Z3380⟩⟩,⟨⟨Z922,Z4608,(R Z7624 u47 47),Z922⟩,⟨(R u117 Z1917 117),(R (R Z5362 u26 26) u102 102),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2737 117),Z6022,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3637,Z7025,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3875,Z7191,(R u68 Z164 68)⟩,⟨(R Z1128 u94 94),Z4732,(R Z7840 u47 47),(R Z1128 u94 94)⟩,⟨(R u106 (R Z2188 u74 74) 106),(R Z5504 u91 91),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u57 Z2928 57),Z6422,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z384,(R (R Z4253 u26 26) u91 91),(R Z7323 u31 31),Z384⟩,⟨(R (R Z1337 u74 74) u94 94),Z5179,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R (R Z2374 u14 14) u42 42),(R (R Z5690 u102 102) u124 124),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3183,(R Z6733 u74 74),Z3183,Z3183⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),Z4390,Z7468,(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R Z1734 u42 42),Z5292,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,Z5841,Z2634,Z2634⟩,⟨Z3470,Z6921,Z3470,Z3470⟩⟩,⟨⟨(R Z969 u91 91),Z4641,(R Z7679 u47 47),(R Z969 u91 91)⟩,⟨(R u103 Z2007 103),(R Z5399 u26 26),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2754 53),(R Z6102 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3697,(R (R Z7050 u47 47) u74 74),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3749,(R (R Z7092 u47 47) u74 74),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),Z4669,(R (R Z7733 u31 31) u94 94),(R u68 Z1015 68)⟩,⟨Z2041,(R Z5424 u91 91),Z2041,Z2041⟩,⟨(R u53 Z2810 53),Z6210,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4134,Z7227,(R u65 Z212 65)⟩,⟨Z1176,(R (R Z5090 u91 91) u102 102),Z1176,Z1176⟩,⟨Z2238,Z5559,Z2238,Z2238⟩,⟨(R u57 Z2948 57),(R (R Z6534 u31 31) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z523,(R Z4293 u26 26),(R Z7385 u47 47),Z523⟩,⟨Z1455,(R Z5204 u26 26),Z1455,Z1455⟩,⟨Z2467,Z5794,Z2467,Z2467⟩,⟨(R u128 Z3304 128),Z6787,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z833,(R Z4478 u102 102),Z7510,Z833⟩,⟨(R u4 Z1822 4),Z5312,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2679,Z5862,Z2679,Z2679⟩,⟨Z3546,(R Z6973 u31 31),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3792,(R Z7126 u74 74),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),Z4690,(R Z7764 u94 94),(R u117 Z1065 117)⟩,⟨Z2083,(R Z5474 u91 91),Z2083,Z2083⟩,⟨(R Z2880 u64 64),Z6298,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z289 15),Z4174,(R (R Z7254 u47 47) u94 94),(R u15 Z289 15)⟩,⟨(R Z1207 u32 32),Z5114,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2279 106),Z5575,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z3014 57),Z6622,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4322 u91 91) u102 102),Z7421,(R u68 Z577 68)⟩,⟨(R (R (R Z1523 u14 14) u26 26) u32 32),Z5228,(R (R (R Z1523 u14 14) u26 26) u32 32),(R (R (R Z1523 u14 14) u26 26) u32 32)⟩,⟨Z2498,Z5813,Z2498,Z2498⟩,⟨Z3339,(R (R Z6845 u47 47) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z897,(R Z4510 u102 102),(R (R Z7588 u31 31) u94 94),Z897⟩,⟨(R u68 Z1860 68),(R Z5336 u26 26),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2718 u124 124),Z5978,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3594,(R Z7003 u31 31),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3840,(R (R Z7170 u47 47) u74 74),(R u4 Z147 4)⟩,⟨Z1103,Z4713,Z7801,Z1103⟩,⟨(R u106 Z2163 106),(R Z5492 u91 91),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u128 Z2903 128),(R Z6362 u94 94),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4228,(R Z7284 u47 47),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),Z5166,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2342,(R (R Z5677 u102 102) u124 124),Z2342,Z2342⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6714,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4363 u91 91),(R Z7449 u94 94),(R u78 Z634 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5277,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2585,(R Z5829 u124 124),Z2585,Z2585⟩,⟨Z3413,Z6902,Z3413,Z3413⟩⟩,⟨⟨Z930,Z4620,Z7638,Z930⟩,⟨Z1935,(R (R Z5387 u26 26) u124 124),Z1935,Z1935⟩,⟨(R u117 Z2741 117),Z6046,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3644,Z7032,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3879,Z7197,(R u68 Z168 68)⟩,⟨(R Z1151 u31 31),Z5064,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2210 u47 47),(R Z5508 u91 91),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2932 121),Z6442,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4265 u26 26) u102 102),(R Z7334 u31 31),(R u1 Z398 1)⟩,⟨Z1343,Z5183,Z1343,Z1343⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z5694 u102 102),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3211,(R Z6742 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z716 15),Z4396,Z7472,(R u15 Z716 15)⟩,⟨(R u106 Z1746 106),Z5296,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2649,Z5845,Z2649,Z2649⟩,⟨Z3481,Z6933,Z3481,Z3481⟩⟩,⟨⟨(R u4 Z978 4),Z4646,(R (R Z7688 u31 31) u94 94),(R u4 Z978 4)⟩,⟨(R u103 Z2011 103),(R Z5403 u26 26),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2758 53),(R Z6122 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3718,(R Z7062 u74 74),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3727,(R Z7070 u74 74),(R u1 Z10 1)⟩,⟨(R u4 Z987 4),Z4653,(R (R Z7702 u31 31) u47 47),(R u4 Z987 4)⟩,⟨(R u103 Z2018 103),(R Z5408 u26 26),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2763 53),(R Z6142 u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3884,(R Z7212 u47 47),(R u68 Z173 68)⟩,⟨Z1156,(R (R Z5076 u26 26) u102 102),Z1156,Z1156⟩,⟨Z2221,(R Z5527 u102 102),Z2221,Z2221⟩,⟨(R u121 Z2937 121),(R Z6482 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4280 u26 26),(R Z7350 u47 47),(R u65 Z430 65)⟩,⟨(R Z1367 u31 31),Z5189,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R (R Z5699 u102 102) u124 124),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R (R Z3237 u31 31) u47 47),Z6752,(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨Z758,Z4408,Z7481,Z758⟩,⟨Z1779,Z5301,Z1779,Z1779⟩,⟨Z2663,(R Z5851 u124 124),Z2663,Z2663⟩,⟨Z3495,Z6940,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R Z7107 u74 74),(R u65 Z28 65)⟩,⟨(R u53 Z1030 53),Z4674,(R (R (R Z7738 u31 31) u47 47) u94 94),(R u53 Z1030 53)⟩,⟨Z2047,(R Z5430 u91 91),Z2047,Z2047⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6226,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z225,Z4158,Z7233,Z225⟩,⟨Z1181,(R Z5097 u91 91),Z1181,Z1181⟩,⟨Z2248,Z5564,Z2248,Z2248⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6562 u94 94),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z546,(R (R Z4302 u26 26) u124 124),Z7403,Z546⟩,⟨(R Z1473 u31 31),(R Z5213 u91 91),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z5799 u124 124),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3317,(R Z6803 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z851 65),(R Z4490 u102 102),(R Z7533 u31 31),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),(R (R Z5321 u26 26) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2690,(R Z5867 u124 124),Z2690,Z2690⟩,⟨Z3575,(R Z6979 u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3808,(R (R (R Z7134 u47 47) u74 74) u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1077,(R Z4697 u124 124),(R (R Z7779 u31 31) u47 47),Z1077⟩,⟨(R u57 Z2102 57),(R Z5479 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z2890 128),(R Z6314 u31 31),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u103 Z323 103),Z4183,(R Z7261 u31 31),(R u103 Z323 103)⟩,⟨(R u96 Z1216 96),(R Z5134 u102 102),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2302,Z5580,Z2302,Z2302⟩,⟨(R (R Z3050 u91 91) u124 124),Z6654,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4342 u91 91),Z7430,(R u68 Z592 68)⟩,⟨Z1594,Z5233,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5818,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,Z6872,Z3355,Z3355⟩⟩,⟨⟨Z908,Z4596,(R (R Z7602 u31 31) u47 47),Z908⟩,⟨(R u53 Z1877 53),(R (R Z5355 u26 26) u102 102),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2726 53),Z5998,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3602,Z7010,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3861,Z7180,(R u4 Z156 4)⟩,⟨Z1118,Z4718,Z7818,Z1118⟩,⟨(R u106 Z2176 106),(R Z5497 u91 91),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2916 57),(R Z6390 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4238,Z7295,(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),Z5172,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2348,(R Z5683 u102 102),Z2348,Z2348⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6721 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4374 u102 102),(R Z7457 u31 31),(R u78 Z687 78)⟩,⟨(R u65 Z1689 65),Z5283,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,Z5834,Z2605,Z2605⟩,⟨Z3422,(R Z6908 u31 31),Z3422,Z3422⟩⟩,⟨⟨Z944,Z4632,(R (R Z7649 u47 47) u94 94),Z944⟩,⟨Z1946,(R Z5392 u26 26),Z1946,Z1946⟩,⟨(R u117 Z2747 117),Z6070,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3675,(R Z7040 u74 74),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R Z7074 u74 74),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),Z4660,(R Z7720 u47 47),(R u68 Z1002 68)⟩,⟨(R u103 Z2024 103),(R (R Z5412 u26 26) u124 124),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2784 117),(R Z6162 u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3942,(R Z7217 u94 94),(R u1 Z180 1)⟩,⟨Z1162,(R Z5082 u26 26),Z1162,Z1162⟩,⟨Z2225,(R Z5531 u102 102),Z2225,Z2225⟩,⟨(R u121 Z2941 121),(R Z6498 u31 31),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z4284 u26 26),(R Z7362 u31 31),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z5193 u26 26) u91 91),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u103 Z2438 103),(R (R Z5705 u102 102) u124 124),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u128 Z3245 128),Z6762,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4414,(R Z7492 u31 31),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1799,Z5305,Z1799,Z1799⟩,⟨Z2668,Z5855,Z2668,Z2668⟩,⟨Z3531,(R Z6949 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R Z7113 u74 74),(R u65 Z32 65)⟩,⟨(R u53 Z1043 53),(R Z4681 u124 124),(R Z7755 u94 94),(R u53 Z1043 53)⟩,⟨(R Z2055 u39 39),(R (R Z5448 u91 91) u102 102),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2845 117),(R Z6258 u31 31),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4165,(R Z7239 u31 31),(R Z250 u14 14)⟩,⟨Z1192,(R Z5101 u91 91),Z1192,Z1192⟩,⟨(R Z2264 u42 42),Z5568,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3000 57),(R (R Z6590 u31 31) u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4307 u26 26),Z7411,(R u4 Z555 4)⟩,⟨(R Z1495 u94 94),(R Z5218 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u128 Z2486 128),Z5803,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3325,(R Z6820 u31 31),Z3325,Z3325⟩⟩,⟨⟨Z871,(R Z4498 u102 102),(R Z7561 u47 47),Z871⟩,⟨(R u4 Z1838 4),(R (R Z5326 u26 26) u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2704,Z5871,Z2704,Z2704⟩,⟨Z3582,Z6986,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3828,(R (R Z7143 u31 31) u74 74),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,Z4702,(R Z7785 u31 31),Z1087⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5484 u91 91),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u128 Z2896 128),Z6330,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4192 u26 26),Z7272,(R u4 Z339 4)⟩,⟨(R u96 Z1223 96),Z5158,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2319 u47 47),(R Z5584 u124 124),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3074 u64 64),(R Z6678 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4353 u91 91),Z7438,(R u15 Z613 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5251 u102 102),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5822,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,(R Z6886 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z915,Z4601,Z7619,Z915⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5359 u26 26) u102 102),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2732 53),(R Z6017 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3620,Z7020,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3868,Z7188,(R u68 Z161 68)⟩,⟨Z1125,(R Z4726 u124 124),Z7835,Z1125⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z5501 u91 91),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u57 Z2922 57),(R Z6410 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4248,(R Z7304 u47 47),(R u68 Z377 68)⟩,⟨Z1329,Z5176,Z1329,Z1329⟩,⟨Z2362,(R Z5687 u102 102),Z2362,Z2362⟩,⟨(R Z3180 u64 64),(R Z6728 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),Z4386,Z7462,(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨Z1706,(R Z5289 u124 124),Z1706,Z1706⟩,⟨Z2611,Z5838,Z2611,Z2611⟩,⟨Z3465,(R Z6914 u47 47),Z3465,Z3465⟩⟩,⟨⟨Z966,Z4636,Z7667,Z966⟩,⟨Z1950,(R Z5396 u26 26),Z1950,Z1950⟩,⟨(R u117 Z2751 117),(R Z6090 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3691,(R (R Z7044 u31 31) u74 74),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R Z7080 u74 74),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R Z4664 u124 124),(R Z7727 u47 47),(R u68 Z1010 68)⟩,⟨(R u103 Z2028 103),(R (R Z5416 u26 26) u124 124),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2806,(R Z6194 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z206 65),(R Z4126 u26 26),Z7221,(R u65 Z206 65)⟩,⟨Z1169,(R Z5086 u26 26),Z1169,Z1169⟩,⟨Z2234,Z5555,Z2234,Z2234⟩,⟨(R u121 Z2945 121),Z6514,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4289 u26 26),(R (R Z7367 u31 31) u47 47),(R u15 Z506 15)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5200 u26 26),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2450 u79 79),Z5791,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6781,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4418,(R Z7503 u31 31),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u103 Z1808 103),Z5309,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2673,Z5859,Z2673,Z2673⟩,⟨Z3539,(R Z6962 u31 31),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,(R Z7122 u74 74),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),Z4685,(R (R Z7760 u47 47) u94 94),(R u117 Z1059 117)⟩,⟨(R u103 Z2065 103),(R (R Z5452 u91 91) u102 102),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2859,(R Z6284 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z268 78),Z4169,Z7246,(R u78 Z268 78)⟩,⟨(R Z1204 u32 32),Z5110,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u106 Z2269 106),Z5572,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3010 57),Z6606,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4311 u26 26),Z7417,(R u4 Z563 4)⟩,⟨Z1499,(R Z5223 u102 102),Z1499,Z1499⟩,⟨(R u128 Z2494 128),Z5809,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3333,Z6833,Z3333,Z3333⟩⟩,⟨⟨(R Z890 u26 26),(R (R Z4504 u102 102) u124 124),Z7576,(R Z890 u26 26)⟩,⟨(R u68 Z1854 68),(R Z5333 u26 26),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2715,Z5962,Z2715,Z2715⟩,⟨Z3589,(R (R Z6998 u47 47) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3833,(R Z7161 u74 74),(R u4 Z144 4)⟩,⟨Z1093,Z4708,(R (R Z7791 u31 31) u47 47),Z1093⟩,⟨(R u121 Z2125 121),(R Z5488 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2900 128),Z6350,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4208 u102 102),Z7279,(R u4 Z346 4)⟩,⟨Z1235,(R Z5162 u124 124),Z1235,Z1235⟩,⟨Z2325,(R Z5673 u102 102),Z2325,Z2325⟩,⟨(R Z3078 u64 64),(R Z6702 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4360 u91 91) u124 124),(R (R Z7444 u31 31) u94 94),(R u78 Z631 78)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5255 u102 102) u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2581,Z5826,Z2581,Z2581⟩,⟨Z3382,(R Z6895 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z924,(R Z4610 u124 124),(R Z7627 u47 47),Z924⟩,⟨Z1926,(R Z5382 u26 26),Z1926,Z1926⟩,⟨(R u117 Z2738 117),Z6034,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3639,(R Z7028 u47 47),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3876,(R Z7193 u31 31),(R u68 Z165 68)⟩,⟨Z1129,(R Z5057 u26 26),(R Z7843 u47 47),Z1129⟩,⟨Z2189,(R Z5505 u91 91),Z2189,Z2189⟩,⟨(R u57 Z2929 57),Z6426,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z387,(R (R Z4254 u26 26) u91 91),(R Z7329 u47 47),Z387⟩,⟨(R Z1338 u74 74),(R Z5180 u124 124),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u106 Z2375 106),(R Z5691 u102 102),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u128 Z3195 128),(R Z6734 u74 74),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4391,Z7469,(R u15 Z706 15)⟩,⟨(R Z1736 u42 42),Z5293,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2635,Z5842,Z2635,Z2635⟩,⟨Z3471,(R Z6923 u31 31),Z3471,Z3471⟩⟩,⟨⟨Z970,Z4642,Z7680,Z970⟩,⟨(R u103 Z2008 103),(R (R Z5400 u26 26) u124 124),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2755 53),(R Z6110 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3701,(R Z7051 u74 74),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R Z7093 u74 74),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),Z4670,(R (R Z7734 u31 31) u94 94),(R u68 Z1016 68)⟩,⟨Z2042,(R Z5425 u91 91),Z2042,Z2042⟩,⟨(R u53 Z2817 53),Z6212,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4142 u102 102),(R Z7228 u94 94),(R u65 Z213 65)⟩,⟨Z1177,(R Z5093 u91 91),Z1177,Z1177⟩,⟨Z2239,Z5560,Z2239,Z2239⟩,⟨(R u57 Z2951 57),(R Z6538 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4294 u26 26),(R Z7389 u47 47),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1469 u31 31),(R (R Z5205 u26 26) u124 124),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2469,Z5795,Z2469,Z2469⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z6790 u47 47),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4480 u102 102),Z7520,(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),(R (R Z5313 u26 26) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2680,(R Z5863 u124 124),Z2680,Z2680⟩,⟨Z3547,Z6974,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3799,(R (R (R Z7128 u31 31) u74 74) u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),Z4692,(R Z7770 u31 31),(R u117 Z1067 117)⟩,⟨(R u57 Z2095 57),(R Z5475 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2881 u64 64),Z6301,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z295 15),Z4175,(R Z7255 u94 94),(R u15 Z295 15)⟩,⟨(R Z1208 u32 32),(R Z5129 u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2281 106),Z5576,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z3015 57),Z6630,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4324 u91 91) u102 102),Z7423,(R u68 Z580 68)⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),Z5229,(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨(R u128 Z2499 128),(R Z5814 u124 124),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3341,(R Z6846 u94 94),Z3341,Z3341⟩⟩,⟨⟨Z899,(R Z4512 u102 102),(R (R Z7594 u47 47) u94 94),Z899⟩,⟨(R u68 Z1862 68),(R (R Z5337 u26 26) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),Z5982,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3595,(R Z7004 u31 31),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3854,Z7174,(R u4 Z152 4)⟩,⟨Z1105,Z4714,Z7803,Z1105⟩,⟨(R u106 Z2164 106),(R Z5493 u91 91),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2904,(R Z6366 u31 31),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z353 4),Z4230,Z7285,(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),Z5168,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2344,(R Z5678 u102 102),Z2344,Z2344⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6716,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4364 u91 91),(R (R Z7450 u47 47) u94 94),(R u78 Z635 78)⟩,⟨Z1659,Z5278,Z1659,Z1659⟩,⟨Z2598,Z5830,Z2598,Z2598⟩,⟨Z3415,Z6903,Z3415,Z3415⟩⟩,⟨⟨Z932,Z4624,(R Z7640 u47 47),Z932⟩,⟨Z1937,(R Z5388 u26 26),Z1937,Z1937⟩,⟨(R u117 Z2742 117),Z6050,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3649,(R Z7034 u47 47),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3880,Z7198,(R u68 Z169 68)⟩,⟨Z1152,Z5067,Z1152,Z1152⟩,⟨(R Z2212 u47 47),(R Z5523 u102 102),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2933 121),Z6450,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4266 u26 26) u102 102),Z7337,(R u1 Z405 1)⟩,⟨Z1349,(R Z5184 u124 124),Z1349,Z1349⟩,⟨(R u78 Z2384 78),(R (R Z5695 u102 102) u124 124),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6745 u47 47) u74 74),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4398,Z7474,(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u106 Z1752 106),Z5297,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2658,(R Z5847 u124 124),Z2658,Z2658⟩,⟨Z3488,Z6934,Z3488,Z3488⟩⟩,⟨⟨(R u4 Z980 4),Z4648,(R Z7691 u94 94),(R u4 Z980 4)⟩,⟨(R u103 Z2012 103),(R Z5404 u26 26),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2759 53),(R Z6126 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3719,(R (R Z7065 u47 47) u74 74),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39750 ok39750)
